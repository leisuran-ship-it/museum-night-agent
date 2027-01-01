#!/usr/bin/env python3
"""
Museum Night Patrol - Daily Case Agent
======================================
A personal agent that lives on a Fly.io Sprite. Every day it:

  1. Generates one original museum deduction case (deterministic per date,
     solver-verified to have exactly one solution).
  2. Serves a mobile-first demo page where you place the five visitors.
  3. Gives hints, judges your placement, and tracks your solving streak.
  4. On a solve, writes the result into a GitHub repo *through the Sprites
     connector gateway* - the Sprite never holds a GitHub token.

Standard library only. No dependencies to install on the Sprite.

GitHub connector usage (the real path, no token on the Sprite):
  The connector gateway base URL looks like
      http://sprite.internal/v1/gateway/github/<connection_id>   (Sprites 2)
      https://api.sprites.dev/v1/gateway/github/<connection_id>  (Sprites 1)
  Appending a GitHub REST path forwards the call with the stored OAuth
  credential attached. No Authorization header is sent by this code.
  Example (from inside the Sprite):
      curl "$GITHUB_GATEWAY_URL/repos/$GITHUB_REPO/contents/results/2027-01-01.json"
  Find the gateway URL on the connector detail page in the Fly dashboard,
  or inside a Sprites 2 Sprite with:  sprite-env connectors find github

Environment:
  PORT                 HTTP port (default 8080; Sprites routes 8080)
  GITHUB_GATEWAY_URL   Sprites connector gateway base for GitHub (optional)
  GITHUB_REPO          "owner/repo" to write results into (optional)
  CASE_SALT            Secret salt for the daily seed. Set it on the Sprite
                       only - it is never committed - so the public
                       generator code cannot be used to pre-compute answers.
  DATA_DIR             Where state.json lives (default ./data)

If GITHUB_GATEWAY_URL / GITHUB_REPO are unset the agent runs local-only and
says so in /api/status and on the demo page. It never fakes a sync.
"""

import base64
import hashlib
import itertools
import json
import os
import random
import threading
import urllib.error
import urllib.request
from datetime import date, datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse, parse_qs

# --------------------------------------------------------------------------
# Case generation
# --------------------------------------------------------------------------

GRID = 5
ROW_NAMES = ["North Gallery", "Portrait Hall", "Central Atrium",
             "Sculpture Court", "South Gallery"]
COL_LETTERS = ["A", "B", "C", "D", "E"]

VISITOR_POOL = [
    ("Ada", "restorer"), ("Bram", "night guard"), ("Cleo", "docent"),
    ("Dario", "photographer"), ("Elif", "archivist"), ("Felix", "donor"),
    ("Greta", "violinist"), ("Hugo", "locksmith"), ("Ines", "painter"),
    ("Jonas", "electrician"), ("Kira", "curator"), ("Liam", "intern"),
    ("Mira", "jeweler"), ("Noah", "historian"), ("Opal", "singer"),
    ("Piotr", "carpenter"), ("Rosa", "botanist"), ("Silas", "poet"),
]
VISITOR_COLORS = ["#f2c14e", "#7fd1c0", "#e88ca0", "#9db8f2", "#c3a6f2"]

EXHIBITS = [
    "the Star Sapphire", "a Ming porcelain vase", "the Brass Astrolabe",
    "a silver reliquary", "the Ivory Chess Queen", "a jade burial mask",
    "the Clockwork Nightingale", "an amber necklace", "the Marble Faun",
    "a gold torc", "the Painted Screen", "a bronze mirror",
]


def _seeded_rng(date_str, salt):
    digest = hashlib.sha256(f"museum-night:{salt}:{date_str}".encode()).hexdigest()
    return random.Random(int(digest[:16], 16))


def _clue_text(clue, names):
    t, a, b, v = clue["type"], clue["a"], clue.get("b"), clue.get("v")
    A = names[a]
    B = names[b] if b is not None else ""
    if t == "row_band":
        band = {0: "the north end (rows 1-2)", 1: "the Central Atrium row",
                2: "the south end (rows 4-5)"}[v]
        return f"{A} was at {band}."
    if t == "col_band":
        band = {0: "the west side (columns A-B)", 1: "the middle column C",
                2: "the east side (columns D-E)"}[v]
        return f"{A} was on {band}."
    if t == "not_col":
        return f"{A} was not in column {COL_LETTERS[v]}."
    if t == "not_row":
        return f"{A} was not in the {ROW_NAMES[v]} (row {v + 1})."
    if t == "exact_row":
        return f"{A} was in the {ROW_NAMES[v]} (row {v + 1})."
    if t == "exact_col":
        return f"{A} was in column {COL_LETTERS[v]}."
    if t == "wall":
        side = {0: "west wall", 1: "east wall", 2: "north wall", 3: "south wall"}[v]
        return f"{A} stood against the {side}."
    if t == "north_of":
        return f"{A} was north of {B}."
    if t == "west_of":
        return f"{A} was west of {B}."
    if t == "adjacent_rows":
        return f"{A} and {B} were in neighboring rows."
    if t == "adjacent_cols":
        return f"{A} and {B} were in neighboring columns."
    if t == "diagonal":
        return f"{A} and {B} stood diagonally adjacent, corner to corner."
    if t == "far_rows":
        return f"{A} and {B} were at least three rows apart."
    raise ValueError(t)


def _clue_holds(clue, pos):
    """pos: list of (row, col) per visitor index."""
    t, a, b, v = clue["type"], clue["a"], clue.get("b"), clue.get("v")
    ra, ca = pos[a]
    if t == "row_band":
        return (0 if ra <= 1 else 1 if ra == 2 else 2) == v
    if t == "col_band":
        return (0 if ca <= 1 else 1 if ca == 2 else 2) == v
    if t == "not_col":
        return ca != v
    if t == "not_row":
        return ra != v
    if t == "exact_row":
        return ra == v
    if t == "exact_col":
        return ca == v
    if t == "wall":
        return [ca == 0, ca == GRID - 1, ra == 0, ra == GRID - 1][v]
    rb, cb = pos[b]
    if t == "north_of":
        return ra < rb
    if t == "west_of":
        return ca < cb
    if t == "adjacent_rows":
        return abs(ra - rb) == 1
    if t == "adjacent_cols":
        return abs(ca - cb) == 1
    if t == "diagonal":
        return abs(ra - rb) == 1 and abs(ca - cb) == 1
    if t == "far_rows":
        return abs(ra - rb) >= 3
    raise ValueError(t)


# Cost = how much a clue gives away. Greedy prefers cheap, informative clues.
CLUE_COST = {
    "not_col": 1.3, "not_row": 1.3, "row_band": 1.0, "col_band": 1.0,
    "north_of": 0.9, "west_of": 0.9, "adjacent_rows": 1.0,
    "adjacent_cols": 1.0, "far_rows": 1.0, "diagonal": 1.3,
    "wall": 1.5, "exact_row": 2.6, "exact_col": 2.6,
}


def _candidate_clues(solution):
    """Every clue of our types that is true of the solution."""
    out = []
    for a in range(GRID):
        ra, ca = solution[a]
        out.append({"type": "row_band", "a": a, "v": 0 if ra <= 1 else 1 if ra == 2 else 2})
        out.append({"type": "col_band", "a": a, "v": 0 if ca <= 1 else 1 if ca == 2 else 2})
        out.append({"type": "exact_row", "a": a, "v": ra})
        out.append({"type": "exact_col", "a": a, "v": ca})
        for v in range(GRID):
            if v != ca:
                out.append({"type": "not_col", "a": a, "v": v})
            if v != ra:
                out.append({"type": "not_row", "a": a, "v": v})
        for v, hit in enumerate([ca == 0, ca == GRID - 1, ra == 0, ra == GRID - 1]):
            if hit:
                out.append({"type": "wall", "a": a, "v": v})
        for b in range(GRID):
            if a == b:
                continue
            rb, cb = solution[b]
            if ra < rb:
                out.append({"type": "north_of", "a": a, "b": b})
            if ca < cb:
                out.append({"type": "west_of", "a": a, "b": b})
            if a < b:
                if abs(ra - rb) == 1:
                    out.append({"type": "adjacent_rows", "a": a, "b": b})
                if abs(ca - cb) == 1:
                    out.append({"type": "adjacent_cols", "a": a, "b": b})
                if abs(ra - rb) == 1 and abs(ca - cb) == 1:
                    out.append({"type": "diagonal", "a": a, "b": b})
                if abs(ra - rb) >= 3:
                    out.append({"type": "far_rows", "a": a, "b": b})
    return out


def all_placements(blocked):
    """Every legal placement: one visitor per row and per column,
    nobody standing on a display case. 5! x 5! = 14400, trivial."""
    blocked = set(map(tuple, blocked))
    perms = list(itertools.permutations(range(GRID)))
    for rows in perms:
        for cols in perms:
            pos = [(rows[i], cols[i]) for i in range(GRID)]
            if any(p in blocked for p in pos):
                continue
            yield pos


def count_solutions(blocked, clues, cap=2):
    n = 0
    for pos in all_placements(blocked):
        if all(_clue_holds(c, pos) for c in clues):
            n += 1
            if n >= cap:
                return n
    return n


def generate_case(date_str, salt=""):
    """Deterministic daily case. Internal dict includes the solution;
    never send it to the client (see public_case)."""
    rng = _seeded_rng(date_str, salt)
    visitors = rng.sample(VISITOR_POOL, GRID)
    names = [v[0] for v in visitors]
    rows = list(range(GRID)); rng.shuffle(rows)
    cols = list(range(GRID)); rng.shuffle(cols)
    solution = [(rows[i], cols[i]) for i in range(GRID)]

    free = [(r, c) for r in range(GRID) for c in range(GRID)
            if (r, c) not in solution]
    rng.shuffle(free)
    blocked = sorted(free[:5])  # display cases nobody can stand on

    # Greedy clue selection until the solver proves a unique solution.
    pool = _candidate_clues(solution)
    rng.shuffle(pool)
    clues, remaining = [], None
    placements = list(all_placements(blocked))
    alive = placements
    while len(alive) > 1:
        best, best_score, best_alive = None, -1.0, None
        for cand in pool:
            if cand in clues:
                continue
            nxt = [p for p in alive if _clue_holds(cand, p)]
            gain = len(alive) - len(nxt)
            if gain <= 0:
                continue
            same_person = sum(1 for c in clues if c["a"] == cand["a"])
            score = gain / CLUE_COST[cand["type"]] / (1 + 0.6 * same_person)
            if score > best_score:
                best, best_score, best_alive = cand, score, nxt
        if best is None:  # cannot happen: exact_row/exact_col always split
            raise RuntimeError("clue pool exhausted before uniqueness")
        clues.append(best)
        alive = best_alive
    assert len(alive) == 1 and [tuple(p) for p in alive[0]] == solution

    exhibit = rng.choice(EXHIBITS)
    return {
        "date": date_str,
        "title": f"Vanished: {exhibit.title()}",
        "story": (
            f"At closing time the lights cut out for ninety seconds. When they "
            f"came back, {exhibit} was gone from its case. Five people were "
            f"still inside, each alone in a different row and a different "
            f"column of the floor plan. Nobody could stand on a display case. "
            f"Place all five visitors where they stood when the lights died."
        ),
        "visitors": [{"name": n, "role": r, "color": VISITOR_COLORS[i]}
                     for i, (n, r) in enumerate(visitors)],
        "blocked": [list(b) for b in blocked],
        "clues": [_clue_text(c, names) for c in clues],
        "_clue_objs": clues,
        "_solution": solution,
    }


def public_case(case):
    """Client-safe view: no solution, no clue internals."""
    return {k: case[k] for k in
            ("date", "title", "story", "visitors", "blocked", "clues")}


# --------------------------------------------------------------------------
# State (streak, hints, attempts, agent log) - local JSON on the Sprite
# --------------------------------------------------------------------------

DATA_DIR = os.environ.get("DATA_DIR", os.path.join(os.path.dirname(
    os.path.abspath(__file__)), "data"))
STATE_PATH = os.path.join(DATA_DIR, "state.json")
_lock = threading.Lock()


def load_state():
    try:
        with open(STATE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {"solved": {}, "hints": {}, "attempts": {}, "log": []}


def save_state(state):
    os.makedirs(DATA_DIR, exist_ok=True)
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=2)
    os.replace(tmp, STATE_PATH)


def log_event(state, msg):
    state["log"] = (state.get("log", []) + [{
        "at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "msg": msg}])[-50:]


def compute_streak(solved_dates, today):
    """Consecutive solved days ending today (or yesterday, still alive)."""
    days = set(solved_dates)
    cursor = today if today.isoformat() in days else today - timedelta(days=1)
    streak = 0
    while cursor.isoformat() in days:
        streak += 1
        cursor -= timedelta(days=1)
    return streak


# --------------------------------------------------------------------------
# GitHub via the Sprites connector gateway
# --------------------------------------------------------------------------

def connector_config():
    return (os.environ.get("GITHUB_GATEWAY_URL", "").rstrip("/"),
            os.environ.get("GITHUB_REPO", "").strip())


def sync_result_to_github(date_str, payload):
    """Write results/<date>.json into the repo through the connector
    gateway (GitHub Contents API). Returns an honest status dict."""
    gateway, repo = connector_config()
    if not gateway or not repo:
        return {"mode": "local-only", "synced": False,
                "reason": "GITHUB_GATEWAY_URL / GITHUB_REPO not set; "
                          "result kept on the Sprite only."}
    path = f"{gateway}/repos/{repo}/contents/results/{date_str}.json"
    headers = {"Accept": "application/vnd.github+json",
               "Content-Type": "application/json",
               "User-Agent": "museum-night-agent"}
    # No Authorization header: the gateway attaches the connector's
    # stored OAuth credential. The Sprite never sees the token.
    sha = None
    try:
        req = urllib.request.Request(path, headers=headers, method="GET")
        with urllib.request.urlopen(req, timeout=10) as resp:
            sha = json.loads(resp.read()).get("sha")
    except urllib.error.HTTPError as e:
        if e.code != 404:
            return {"mode": "github-connector", "synced": False,
                    "reason": f"GET contents -> HTTP {e.code}"}
    except OSError as e:
        return {"mode": "github-connector", "synced": False,
                "reason": f"gateway unreachable: {e}"}
    body = {"message": f"Museum Night Patrol: case {date_str} solved",
            "content": base64.b64encode(
                json.dumps(payload, indent=2).encode()).decode()}
    if sha:
        body["sha"] = sha
    try:
        req = urllib.request.Request(
            path, data=json.dumps(body).encode(), headers=headers, method="PUT")
        with urllib.request.urlopen(req, timeout=10) as resp:
            data = json.loads(resp.read())
        return {"mode": "github-connector", "synced": True,
                "url": (data.get("content") or {}).get("html_url")}
    except urllib.error.HTTPError as e:
        return {"mode": "github-connector", "synced": False,
                "reason": f"PUT contents -> HTTP {e.code}: "
                          f"{e.read().decode(errors='replace')[:200]}"}
    except OSError as e:
        return {"mode": "github-connector", "synced": False,
                "reason": f"gateway unreachable: {e}"}


# --------------------------------------------------------------------------
# Agent actions
# --------------------------------------------------------------------------

SALT = os.environ.get("CASE_SALT", "")


def today_str():
    return datetime.now(timezone.utc).date().isoformat()


def action_today(date_str):
    case = generate_case(date_str, SALT)
    with _lock:
        state = load_state()
        if not any(e["msg"].endswith(f"case {date_str} ready")
                   for e in state["log"][-5:]):
            log_event(state, f"Generated daily case {date_str} "
                             f"({len(case['clues'])} clues, unique solution verified); "
                             f"case {date_str} ready")
            save_state(state)
        out = public_case(case)
        out["hints_used"] = len(state["hints"].get(date_str, []))
        out["solved_today"] = date_str in state["solved"]
        out["streak"] = compute_streak(state["solved"].keys(),
                                       date.fromisoformat(today_str()))
        return out


def action_hint(date_str):
    case = generate_case(date_str, SALT)
    with _lock:
        state = load_state()
        hinted = state["hints"].setdefault(date_str, [])
        remaining = [i for i in range(GRID) if i not in hinted]
        if not remaining:
            return {"error": "All five visitors already revealed by hints."}
        idx = remaining[0]
        hinted.append(idx)
        log_event(state, f"Hint given for {date_str}: "
                         f"{case['visitors'][idx]['name']} revealed "
                         f"({len(hinted)} hint(s) used)")
        save_state(state)
        r, c = case["_solution"][idx]
        return {"visitor": case["visitors"][idx]["name"], "index": idx,
                "row": r, "col": c, "hints_used": len(hinted)}


def action_submit(date_str, placement):
    """placement: {visitor_name: [row, col]}. Returns correct count only -
    never which visitors are right - so it cannot be brute-forced cheaply."""
    case = generate_case(date_str, SALT)
    names = [v["name"] for v in case["visitors"]]
    blocked = set(map(tuple, case["blocked"]))
    try:
        pos = [tuple(placement[n]) for n in names]
    except (KeyError, TypeError):
        return {"error": "Place all five visitors first."}
    if (len({r for r, _ in pos}) != GRID or len({c for _, c in pos}) != GRID
            or any(p in blocked for p in pos)
            or any(not (0 <= r < GRID and 0 <= c < GRID) for r, c in pos)):
        return {"error": "Illegal placement: one visitor per row and column, "
                         "and nobody on a display case."}
    correct = sum(1 for i in range(GRID) if pos[i] == case["_solution"][i])
    solved = correct == GRID
    with _lock:
        state = load_state()
        state["attempts"][date_str] = state["attempts"].get(date_str, 0) + 1
        already = date_str in state["solved"]
        sync = None
        if solved and not already:
            record = {
                "date": date_str, "title": case["title"],
                "hints_used": len(state["hints"].get(date_str, [])),
                "attempts": state["attempts"][date_str],
                "solved_at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            }
            sync = sync_result_to_github(date_str, record)
            record["github_sync"] = sync
            state["solved"][date_str] = record
            log_event(state, f"Case {date_str} SOLVED "
                             f"({record['hints_used']} hints, "
                             f"{record['attempts']} attempts). "
                             f"GitHub sync: {sync['mode']}"
                             + ("" if sync["synced"] else f" ({sync.get('reason','')})"))
        elif solved:
            log_event(state, f"Case {date_str} submitted correct again (already solved).")
        else:
            log_event(state, f"Submission for {date_str}: {correct}/5 correct.")
        save_state(state)
        return {"correct": correct, "solved": solved, "already_solved": already,
                "attempts": state["attempts"][date_str],
                "streak": compute_streak(state["solved"].keys(),
                                         date.fromisoformat(today_str())),
                "github_sync": sync}


def action_status():
    gateway, repo = connector_config()
    with _lock:
        state = load_state()
    return {
        "agent": "Museum Night Patrol - Daily Case Agent",
        "today": today_str(),
        "streak": compute_streak(state["solved"].keys(),
                                 date.fromisoformat(today_str())),
        "solved_dates": sorted(state["solved"].keys()),
        "connector": {
            "provider": "github",
            "configured": bool(gateway and repo),
            "mode": "github-connector" if gateway and repo else "local-only",
            "repo": repo or None,
            "note": ("Results are written to results/<date>.json through the "
                     "Sprites connector gateway; no token on the Sprite."
                     if gateway and repo else
                     "Set GITHUB_GATEWAY_URL + GITHUB_REPO to enable sync."),
        },
        "log": state["log"][-12:],
    }


# --------------------------------------------------------------------------
# Demo page (mobile-first, pure CSS - deep gallery + warm lamplight)
# --------------------------------------------------------------------------

DEMO_HTML = """<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Museum Night Patrol - Daily Case Agent</title>
<style>
*{box-sizing:border-box} body{margin:0;font-family:Georgia,'Times New Roman',serif;
background:radial-gradient(120% 60% at 50% 0%,#3a2c18 0%,#171310 55%,#0d0b09 100%);
color:#f3e9d2;min-height:100vh}
.wrap{max-width:480px;margin:0 auto;padding:18px 16px 40px}
h1{font-size:26px;margin:6px 0 2px;color:#f2c14e;letter-spacing:.5px}
.sub{font-size:13px;color:#cbb98f;margin-bottom:12px}
.card{background:rgba(255,244,214,.06);border:1px solid rgba(242,193,78,.35);
border-radius:14px;padding:14px;margin:12px 0}
.stats{display:flex;gap:8px;flex-wrap:wrap;font-size:13px}
.pill{border:1px solid rgba(242,193,78,.5);border-radius:999px;padding:4px 10px}
.pill b{color:#f2c14e}
#title{font-size:19px;color:#ffe9b0;margin:0 0 6px}
#story{font-size:14.5px;line-height:1.55;color:#e8dcc0;margin:0}
.board{display:grid;grid-template-columns:repeat(5,1fr);gap:6px;margin:6px 0}
.cell{aspect-ratio:1;border-radius:10px;border:1px solid rgba(242,193,78,.35);
background:linear-gradient(160deg,rgba(255,233,176,.10),rgba(0,0,0,.25));
color:#f3e9d2;font-size:11px;cursor:pointer;padding:2px;position:relative;
display:flex;flex-direction:column;align-items:center;justify-content:center;gap:1px}
.cell.blocked{background:repeating-linear-gradient(45deg,#241c12,#241c12 6px,#2e2415 6px,#2e2415 12px);
color:#9a855c;cursor:not-allowed}
.cell .who{font-size:15px;font-weight:bold}
.cell .role{font-size:9.5px;opacity:.85}
.cell.hinted{outline:2px solid #f2c14e;outline-offset:-2px}
.coord{position:absolute;top:3px;left:5px;font-size:9px;color:#b7a276}
.chips{display:flex;gap:6px;flex-wrap:wrap}
.chip{border:2px solid;border-radius:999px;padding:6px 11px;background:rgba(0,0,0,.35);
color:#f3e9d2;font-family:inherit;font-size:14px;cursor:pointer}
.chip.sel{background:#f2c14e;color:#241a08;font-weight:bold;box-shadow:0 0 0 3px rgba(242,193,78,.45)}
.chip.placed{opacity:.45}
ol{margin:6px 0;padding-left:22px;font-size:14.5px;line-height:1.6}
.btns{display:flex;gap:10px;margin-top:12px}
button.act{flex:1;padding:13px;border-radius:12px;border:1px solid #f2c14e;
font-family:inherit;font-size:16px;cursor:pointer}
#hintBtn{background:transparent;color:#f2c14e}
#submitBtn{background:#f2c14e;color:#241a08;font-weight:bold}
#result{font-size:15.5px;line-height:1.5;min-height:22px;margin-top:10px;color:#ffe9b0}
#log{font-family:ui-monospace,Menlo,monospace;font-size:11.5px;line-height:1.6;
color:#b7c9a8;white-space:pre-wrap;word-break:break-word}
h2{font-size:15px;color:#f2c14e;margin:0 0 8px;letter-spacing:1px;text-transform:uppercase}
.small{font-size:12px;color:#b7a276;line-height:1.5}
</style></head><body><div class="wrap">
<h1>🏛 Museum Night Patrol</h1>
<div class="sub">One case a day · a personal agent on a Fly.io Sprite —
hints, judging, streak, and results synced to GitHub via a Sprites connector.</div>
<div class="stats">
  <span class="pill">📅 <b id="date">…</b></span>
  <span class="pill">🔥 streak <b id="streak">0</b></span>
  <span class="pill">💡 hints <b id="hints">0</b></span>
  <span class="pill">🔌 GitHub connector <b id="conn">…</b></span>
</div>
<div class="card"><p id="title">Loading tonight's case…</p><p id="story"></p></div>
<div class="card">
  <h2>Floor plan — tap a visitor, then a room</h2>
  <div class="board" id="board"></div>
  <div class="chips" id="chips"></div>
  <div class="btns">
    <button class="act" id="hintBtn">💡 Hint</button>
    <button class="act" id="submitBtn">Accuse / Submit</button>
  </div>
  <div id="result"></div>
</div>
<div class="card"><h2>Witness statements (all true)</h2><ol id="clues"></ol>
<p class="small">One visitor per row and per column. Hatched cells are display
cases — nobody stands there. The agent verified this case has exactly one solution.</p></div>
<div class="card"><h2>Agent log</h2><div id="log">…</div></div>
</div>
<script>
let C=null, selected=null, placement={}, hinted={};
const $=id=>document.getElementById(id);
async function api(path,opts){const r=await fetch(path,opts);return r.json();}
function render(){
  $('date').textContent=C.date; $('title').textContent=C.title;
  $('story').textContent=C.story; $('hints').textContent=C.hints_used;
  $('streak').textContent=C.streak;
  $('clues').innerHTML=C.clues.map(c=>'<li>'+c+'</li>').join('');
  const blocked=new Set(C.blocked.map(b=>b[0]+','+b[1]));
  const at={}; for(const n in placement) at[placement[n][0]+','+placement[n][1]]=n;
  let h='';
  for(let r=0;r<5;r++)for(let c=0;c<5;c++){
    const k=r+','+c, name=at[k];
    const v=name?C.visitors.find(x=>x.name===name):null;
    h+='<button class="cell'+(blocked.has(k)?' blocked':'')+(hinted[name]?' hinted':'')+
       '" data-r="'+r+'" data-c="'+c+'"><span class="coord">'+'ABCDE'[c]+(r+1)+'</span>'+
       (blocked.has(k)?'🗄 case':v?'<span class="who" style="color:'+v.color+'">'+v.name+
       '</span><span class="role">'+v.role+'</span>':'')+'</button>';
  }
  $('board').innerHTML=h;
  document.querySelectorAll('.cell').forEach(el=>el.onclick=()=>tap(+el.dataset.r,+el.dataset.c));
  $('chips').innerHTML=C.visitors.map(v=>
    '<button class="chip'+(selected===v.name?' sel':'')+(placement[v.name]?' placed':'')+
    '" style="border-color:'+v.color+'" data-n="'+v.name+'">'+v.name+' · '+v.role+'</button>').join('');
  document.querySelectorAll('.chip').forEach(el=>el.onclick=()=>{
    selected=(selected===el.dataset.n?null:el.dataset.n); render();
    $('result').textContent=selected?('👉 '+selected+' selected — now tap a room on the floor plan.'):'Pick a visitor chip first, then tap a room.';});
}
function tap(r,c){
  if(C.blocked.some(b=>b[0]===r&&b[1]===c)){$('result').textContent='🗄 That is a display case — nobody can stand there. Pick an empty room.';return;}
  const occupant=Object.keys(placement).find(n=>placement[n][0]===r&&placement[n][1]===c);
  if(occupant&&(!selected||selected===occupant)){delete placement[occupant];render();return;}
  if(!selected){$('result').textContent='Pick a visitor chip first, then tap a room.';return;}
  if(occupant)delete placement[occupant];
  placement[selected]=[r,c]; selected=null; render();
}
async function refreshStatus(){
  const s=await api('/api/status');
  $('conn').textContent=s.connector.configured?('on · '+s.connector.repo):'local-only';
  $('streak').textContent=s.streak;
  $('log').textContent=s.log.map(e=>e.at.slice(11,19)+'  '+e.msg).join('\\n')||'(quiet night)';
}
$('hintBtn').onclick=async()=>{
  const h=await api('/api/hint',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'});
  if(h.error){$('result').textContent=h.error;return;}
  placement[h.visitor]=[h.row,h.col]; hinted[h.visitor]=true; C.hints_used=h.hints_used;
  $('result').textContent='💡 The agent whispers: '+h.visitor+' stood at '+'ABCDE'[h.col]+(h.row+1)+'.';
  render(); refreshStatus();
};
$('submitBtn').onclick=async()=>{
  const r=await api('/api/submit',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({placement})});
  if(r.error){$('result').textContent='⚠ '+r.error;return;}
  C.streak=r.streak;
  $('result').textContent=r.solved
    ?'🎉 Case solved! Streak '+r.streak+' day(s). '+(r.github_sync
      ?(r.github_sync.synced?'Result written to GitHub via the Sprites connector.'
        :'GitHub sync: '+r.github_sync.mode+' — '+(r.github_sync.reason||''))
      :'Already on record.')
    :'🔦 '+r.correct+'/5 visitors are correctly placed. Keep deducing.';
  render(); refreshStatus();
};
(async()=>{C=await api('/api/today');render();refreshStatus();
  if(C.solved_today)$('result').textContent='✅ Tonight\\'s case is already solved. Come back tomorrow.';})();
</script></body></html>
"""


# --------------------------------------------------------------------------
# HTTP server
# --------------------------------------------------------------------------

class Handler(BaseHTTPRequestHandler):
    def _json(self, obj, code=200):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _date_param(self, qs, body=None):
        d = (body or {}).get("date") or qs.get("date", [None])[0] or today_str()
        date.fromisoformat(d)  # validate; raises ValueError on garbage
        return d

    def do_GET(self):
        u = urlparse(self.path)
        qs = parse_qs(u.query)
        try:
            if u.path == "/":
                body = DEMO_HTML.encode()
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)
            elif u.path == "/api/today":
                self._json(action_today(self._date_param(qs)))
            elif u.path == "/api/status":
                self._json(action_status())
            elif u.path == "/healthz":
                self._json({"ok": True})
            else:
                self._json({"error": "not found"}, 404)
        except ValueError:
            self._json({"error": "bad date, want YYYY-MM-DD"}, 400)

    def do_POST(self):
        u = urlparse(self.path)
        qs = parse_qs(u.query)
        try:
            length = int(self.headers.get("Content-Length") or 0)
            body = json.loads(self.rfile.read(length) or b"{}")
            d = self._date_param(qs, body)
            if u.path == "/api/hint":
                self._json(action_hint(d))
            elif u.path == "/api/submit":
                self._json(action_submit(d, body.get("placement") or {}))
            else:
                self._json({"error": "not found"}, 404)
        except (ValueError, json.JSONDecodeError):
            self._json({"error": "bad request"}, 400)

    def log_message(self, fmt, *args):  # keep Sprite logs readable
        print(f"{self.address_string()} {fmt % args}", flush=True)


def main():
    port = int(os.environ.get("PORT", "8080"))
    server = ThreadingHTTPServer(("0.0.0.0", port), Handler)
    gateway, repo = connector_config()
    print(f"Museum Night Patrol agent on 0.0.0.0:{port} | "
          f"GitHub connector: {'configured -> ' + repo if gateway and repo else 'local-only'}",
          flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
