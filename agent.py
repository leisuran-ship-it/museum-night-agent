#!/usr/bin/env python3
"""
Museum Night Patrol - Deduction Agent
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
ROW_NAMES = ["north wing", "portrait wing", "central wing",
             "sculpture wing", "south wing"]
COL_LETTERS = ["A", "B", "C", "D", "E"]

# Six museum rooms partition the 5x5 floor; layouts rotate per case.
ROOMS = [
    ("Astronomy Corner", "#c9d4ee", "🔭"),
    ("Reading Room", "#f2e3bd", "📚"),
    ("Archive Vault", "#ecd9b8", "🗄️"),
    ("Coffee Nook", "#f3d2c2", "☕"),
    ("Restoration Lab", "#c4e2d4", "🛠️"),
    ("Sculpture Court", "#ddcdf0", "🗿"),
]
ROOM_LAYOUTS = [
    [0,0,1,1,2, 0,0,1,2,2, 3,3,1,2,4, 3,5,5,4,4, 5,5,5,4,4],
    [1,1,0,2,2, 1,3,0,0,2, 3,3,0,4,4, 5,3,4,4,2, 5,5,5,4,2],
    [2,2,1,1,0, 2,3,3,1,0, 4,3,3,0,0, 4,4,5,5,0, 4,5,5,5,1],
    [0,1,1,2,2, 0,0,1,2,3, 4,0,1,3,3, 4,4,5,5,3, 4,5,5,5,3],
]
FURNITURE = [("📦","crate"),("🗄️","cabinet"),
             ("🪞","mirror stand"),("🏺","vase"),("🕯️","candelabra")]

VISITOR_POOL = [
    ("Ada", "restorer"), ("Bram", "night guard"), ("Cleo", "docent"),
    ("Dario", "photographer"), ("Elif", "archivist"), ("Felix", "donor"),
    ("Greta", "violinist"), ("Hugo", "locksmith"), ("Ines", "painter"),
    ("Jonas", "electrician"), ("Kira", "curator"), ("Liam", "intern"),
    ("Mira", "jeweler"), ("Noah", "historian"), ("Opal", "singer"),
    ("Piotr", "carpenter"), ("Rosa", "botanist"), ("Silas", "poet"),
]
VISITOR_COLORS = ["#b8860b", "#0f766e", "#be185d", "#1d4ed8", "#7c3aed"]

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
        band = {0: "the north end (rows 1-2)", 1: "the Central Atrium row (row 3)",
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
    if t == "in_room":
        return f"{A} was in the {ROOMS[v][0]}."
    if t == "not_room":
        return f"{A} was not in the {ROOMS[v][0]}."
    if t == "same_room":
        return f"{A} and {B} were in the same room."
    if t == "diff_room":
        return f"{A} and {B} were in different rooms."
    if t == "beside_furniture":
        return f"{A} stood beside the {clue['label']}."
    if t == "room_has":
        return f"{A} was in a room with a {clue['label']}."
    if t == "alone_room":
        return f"{A} was alone in their room."
    if t == "shared_room":
        return f"{A} shared their room with another visitor."
    if t == "beside_person":
        return f"{A} stood beside {B}."
    if t == "not_beside_person":
        return f"{A} did not stand beside {B}."
    if t == "room_north_of":
        return f"{A}'s room was north of {B}'s room."
    if t == "room_west_of":
        return f"{A}'s room was west of {B}'s room."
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
    if t in ("in_room", "not_room"):
        room = clue["rooms"][ra * GRID + ca]
        return (room == v) if t == "in_room" else (room != v)
    if t == "beside_furniture":
        return abs(ra - clue["fr"]) + abs(ca - clue["fc"]) == 1
    if t == "room_has":
        return clue["rooms"][ra * GRID + ca] == clue["rooms"][clue["fr"] * GRID + clue["fc"]]
    rb, cb = pos[b] if b is not None else (ra, ca)
    if t in ("alone_room", "shared_room"):
        others = [p for i, p in enumerate(pos) if i != a]
        same = any(clue["rooms"][p[0] * GRID + p[1]] == clue["rooms"][ra * GRID + ca] for p in others)
        return (not same) if t == "alone_room" else same
    if t in ("room_north_of", "room_west_of"):
        def centroid(room):
            cells = [(i // GRID, i % GRID) for i, x in enumerate(clue["rooms"]) if x == room]
            return (sum(r for r, c in cells) / len(cells),
                    sum(c for r, c in cells) / len(cells))
        ca_ = centroid(clue["rooms"][ra * GRID + ca])
        cb_ = centroid(clue["rooms"][rb * GRID + cb])
        return ca_[0] < cb_[0] if t == "room_north_of" else ca_[1] < cb_[1]
    if t in ("beside_person", "not_beside_person"):
        adj = abs(ra - rb) + abs(ca - cb) == 1
        return adj if t == "beside_person" else not adj
    if t in ("same_room", "diff_room"):
        same = clue["rooms"][ra * GRID + ca] == clue["rooms"][rb * GRID + cb]
        return same if t == "same_room" else not same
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
    if t == "in_room":
        return f"{A} was in the {ROOMS[v][0]}."
    if t == "not_room":
        return f"{A} was not in the {ROOMS[v][0]}."
    if t == "same_room":
        return f"{A} and {B} were in the same room."
    if t == "diff_room":
        return f"{A} and {B} were in different rooms."
    if t == "beside_furniture":
        return f"{A} stood beside the {clue['label']}."
    if t == "room_has":
        return f"{A} was in a room with a {clue['label']}."
    if t == "alone_room":
        return f"{A} was alone in their room."
    if t == "shared_room":
        return f"{A} shared their room with another visitor."
    if t == "beside_person":
        return f"{A} stood beside {B}."
    if t == "not_beside_person":
        return f"{A} did not stand beside {B}."
    if t == "room_north_of":
        return f"{A}'s room was north of {B}'s room."
    if t == "room_west_of":
        return f"{A}'s room was west of {B}'s room."
    if t == "far_rows":
        return abs(ra - rb) >= 3
    raise ValueError(t)


# Cost = how much a clue gives away. Greedy prefers cheap, informative clues.
CLUE_COST = {
    "not_col": 1.3, "not_row": 1.3, "row_band": 1.0, "col_band": 1.0,
    "north_of": 0.9, "west_of": 0.9, "adjacent_rows": 1.0,
    "adjacent_cols": 1.0, "far_rows": 1.0, "diagonal": 1.3,
    "wall": 1.5, "exact_row": 2.6, "exact_col": 2.6,
    "in_room": 1.4, "not_room": 1.2, "same_room": 1.1, "diff_room": 1.1,
    "beside_furniture": 1.6, "beside_person": 1.5, "not_beside_person": 1.2, "room_north_of": 1.0, "room_west_of": 1.0, "room_has": 1.3, "alone_room": 1.1, "shared_room": 1.1,
}


def _candidate_clues(solution, rooms=None, furniture=None):
    """Room-and-furniture clues only: no rows, columns or compass."""
    out = []
    if not rooms:
        return out
    for a in range(GRID):
        ra, ca = solution[a]
        my = rooms[ra * GRID + ca]
        out.append({"type": "in_room", "a": a, "v": my, "rooms": rooms})
        for v in range(len(ROOMS)):
            if v != my:
                out.append({"type": "not_room", "a": a, "v": v, "rooms": rooms})
        shared = any(i != a and rooms[p[0] * GRID + p[1]] == my
                     for i, p in enumerate(solution))
        out.append({"type": "shared_room" if shared else "alone_room",
                    "a": a, "rooms": rooms})
        for f in (furniture or []):
            if abs(ra - f["row"]) + abs(ca - f["col"]) == 1:
                out.append({"type": "beside_furniture", "a": a,
                            "fr": f["row"], "fc": f["col"],
                            "label": f["label"], "rooms": rooms})
            if rooms[f["row"] * GRID + f["col"]] == my:
                out.append({"type": "room_has", "a": a,
                            "fr": f["row"], "fc": f["col"],
                            "label": f["label"], "rooms": rooms})
        for b in range(GRID):
            if a < b:
                same = my == rooms[solution[b][0] * GRID + solution[b][1]]
                out.append({"type": "same_room" if same else "diff_room",
                            "a": a, "b": b, "rooms": rooms})
                def cent(room):
                    cells = [(i // GRID, i % GRID) for i, x in enumerate(rooms) if x == room]
                    return (sum(r for r, c in cells) / len(cells),
                            sum(c for r, c in cells) / len(cells))
                ca_ = cent(my); cb_ = cent(rooms[solution[b][0] * GRID + solution[b][1]])
                if ca_[0] != cb_[0]:
                    out.append({"type": "room_north_of",
                                "a": a if ca_[0] < cb_[0] else b,
                                "b": b if ca_[0] < cb_[0] else a, "rooms": rooms})
                if ca_[1] != cb_[1]:
                    out.append({"type": "room_west_of",
                                "a": a if ca_[1] < cb_[1] else b,
                                "b": b if ca_[1] < cb_[1] else a, "rooms": rooms})
                adj = (abs(ra - solution[b][0]) + abs(ca - solution[b][1]) == 1)
                out.append({"type": "beside_person" if adj else "not_beside_person",
                            "a": a, "b": b, "rooms": rooms})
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
    clues = None
    for _attempt in range(60):
        rows = list(range(GRID)); rng.shuffle(rows)
        cols = list(range(GRID)); rng.shuffle(cols)
        solution = [(rows[i], cols[i]) for i in range(GRID)]

        free = [(r, c) for r in range(GRID) for c in range(GRID)
                if (r, c) not in solution]
        rng.shuffle(free)
        blocked = sorted(free[:5])  # display cases nobody can stand on

        # Greedy clue selection until the solver proves a unique solution.
        rooms = list(rng.choice(ROOM_LAYOUTS))
        furniture = [{"row": r, "col": c, "icon": FURNITURE[k % len(FURNITURE)][0],
                      "label": FURNITURE[k % len(FURNITURE)][1]}
                     for k, (r, c) in enumerate(blocked)]
        pool = _candidate_clues(solution, rooms, furniture)
        rng.shuffle(pool)
        clues, remaining = [], None
        placements = list(all_placements(blocked))
        alive = placements
        # Seed with two room clues so every case is about the rooms, too.
        room_pool = [c for c in pool if c["type"] in ("in_room", "same_room")]
        rng.shuffle(room_pool)
        seeded_people = set()
        for cand in room_pool:
            if len(clues) >= 2:
                break
            if cand["a"] in seeded_people:
                continue
            nxt = [p for p in alive if _clue_holds(cand, p)]
            if 1 < len(nxt) < len(alive):
                clues.append(cand); alive = nxt; seeded_people.add(cand["a"])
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
                clues = None; break
            clues.append(best)
            alive = best_alive

        if clues is not None and len(alive) == 1:
            room_people = {}
            for i, (r, c) in enumerate(solution):
                room_people.setdefault(rooms[r * GRID + c], []).append(i)
            pairs = [v for v in room_people.values() if len(v) == 2]
            if pairs:
                owner_idx, culprit_idx = pairs[0]
                break
            clues = None
    if clues is not None:
        for cand in pool:
            if len(clues) >= 6:
                break
            if cand not in clues and cand["type"] in (
                    "in_room", "beside_furniture", "beside_person", "same_room"):
                clues.append(cand)
    if clues is None or len(alive) != 1:
        raise RuntimeError("could not generate a unique room-clue case")
    exhibit = rng.choice(EXHIBITS)
    return {
        "date": date_str,
        "title": f"Vanished: {exhibit.title()}",
        "story": (
            f"At closing time the lights cut out for ninety seconds. When they "
            f"came back, {exhibit} was gone from its case. Five people were "
            f"still inside, each alone in a different row and a different "
            f"column of the floor plan. Nobody could stand on a display case. "
            f"Place all five visitors where they stood when the lights died. "
            f"The thief was alone in a room with {names[owner_idx]}, the "
            f"exhibit's owner — accuse them once everyone is placed."
        ),
        "visitors": [{"name": n, "role": r, "color": VISITOR_COLORS[i]}
                     for i, (n, r) in enumerate(visitors)],
        "blocked": [list(b) for b in blocked],
        "rooms": rooms,
        "room_defs": [{"name": n, "color": c, "icon": i} for n, c, i in ROOMS],
        "furniture": furniture,
        "clues": [_clue_text(c, names) for c in clues],
        "owner": names[owner_idx],
        "_culprit": names[culprit_idx],
        "_clue_objs": clues,
        "_solution": solution,
    }


def public_case(case):
    """Client-safe view: no solution, no clue internals."""
    return {k: case[k] for k in
            ("date", "title", "story", "visitors", "blocked", "clues", "owner",
             "rooms", "room_defs", "furniture")}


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
            log_event(state, f"Generated case {date_str} "
                             f"({len(case['clues'])} clues, unique solution verified); "
                             f"case {date_str} ready")
            save_state(state)
        out = public_case(case)
        out["hints_used"] = len(state["hints"].get(date_str, []))
        out["hinted"] = {case["visitors"][i]["name"]: list(case["_solution"][i])
                         for i in state["hints"].get(date_str, [])}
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
        tier = state.setdefault("hint_tier", {}).get(date_str, 0) % 3 + 1
        state["hint_tier"][date_str] = tier
        r0, c0 = case["_solution"][idx]
        room_name = case["room_defs"][case["rooms"][r0 * GRID + c0]]["name"]
        if tier < 3:
            log_event(state, f"Hint tier {tier} for {date_str}: "
                             f"{case['visitors'][idx]['name']}")
            save_state(state)
            msg = (f"{case['visitors'][idx]['name']} was in the {room_name}."
                   if tier == 1 else
                   f"Look in the {room_name} — one spot there fits every clue.")
            return {"visitor": case["visitors"][idx]["name"], "tier": tier,
                    "message": msg, "hints_used": len(hinted)}
        hinted.append(idx)
        log_event(state, f"Hint given for {date_str}: "
                         f"{case['visitors'][idx]['name']} revealed "
                         f"({len(hinted)} hint(s) used)")
        save_state(state)
        r, c = case["_solution"][idx]
        return {"visitor": case["visitors"][idx]["name"], "index": idx,
                "tier": 3, "row": r, "col": c, "hints_used": len(hinted)}


def action_submit(date_str, placement, culprit=None):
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
    culprit_ok = culprit == case["_culprit"]
    solved = correct == GRID and culprit_ok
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
            log_event(state, f"Submission for {date_str}: {correct}/5 correct, "
                             f"culprit {'right' if culprit_ok else 'wrong'}.")
        save_state(state)
        mistakes = max(0, state["attempts"][date_str] - (1 if solved else 0))
        hints_n = len(state["hints"].get(date_str, []))
        stars = 0 if mistakes >= 3 else (3 if hints_n <= 2 and mistakes == 0
                else 2 if hints_n <= 5 and mistakes <= 1 else 1)
        return {"correct": correct, "solved": solved, "already_solved": already,
                "culprit_ok": culprit_ok, "mistakes": mistakes, "stars": stars,
                "culprit": case["_culprit"] if solved else None,
                "attempts": state["attempts"][date_str],
                "streak": compute_streak(state["solved"].keys(),
                                         date.fromisoformat(today_str())),
                "github_sync": sync}


def action_status():
    gateway, repo = connector_config()
    with _lock:
        state = load_state()
    return {
        "agent": "Museum Night Patrol - Deduction Agent",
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
<title>Museum Night Patrol - Deduction Agent</title>
<style>
*{box-sizing:border-box} body{margin:0;font-family:Georgia,'Times New Roman',serif;
background:radial-gradient(120% 60% at 50% 0%,#fdf6e3 0%,#f7ecd2 55%,#f1e2c4 100%);
color:#4a3520;min-height:100vh}
.wrap{max-width:1120px;margin:0 auto;padding:22px 28px 40px}
.layout{display:grid;grid-template-columns:400px 1fr;gap:20px;align-items:start}
@media(max-width:820px){.layout{grid-template-columns:1fr}}
h1{font-size:26px;margin:6px 0 2px;color:#8a5a12;letter-spacing:.5px}
.sub{font-size:13px;color:#8a6d4a;margin-bottom:12px}
.card{background:rgba(255,252,244,.85);border:1px solid #e3cf9f;box-shadow:0 6px 24px rgba(138,90,18,.10);
border-radius:14px;padding:14px;margin:12px 0}
.stats{display:flex;gap:8px;flex-wrap:wrap;font-size:13px}
.pill{border:1px solid #d9bd7f;background:rgba(255,252,244,.8);border-radius:999px;padding:4px 10px}
.pill b{color:#8a5a12}
#title{font-size:19px;color:#8a5a12;margin:0 0 6px}
#story{font-size:14.5px;line-height:1.55;color:#5d4630;margin:0}
.board{user-select:none;-webkit-user-select:none;display:grid;grid-template-columns:repeat(5,1fr);gap:0;margin:6px 0;border:4px solid #4a3520;border-radius:14px;overflow:hidden}
.cell{aspect-ratio:1;border-radius:0;border:1px solid #b9a888;
background:linear-gradient(160deg,rgba(255,233,176,.10),rgba(0,0,0,.25));
color:#3a2c1c;font-size:11px;cursor:pointer;padding:2px;position:relative;
display:flex;flex-direction:column;align-items:center;justify-content:center;gap:1px}
.cell.blocked{cursor:not-allowed}
.cell.blocked::after{content:'';position:absolute;inset:0;pointer-events:none;
background:repeating-linear-gradient(45deg,transparent 0 9px,rgba(74,53,32,.28) 9px 11px)}
.cell .who{font-size:15px;font-weight:bold}
.cell .roomtag{position:absolute;bottom:3px;left:2px;
background:rgba(255,255,255,.92);color:#4a3520;font-size:8px;padding:1px 5px;
border-radius:999px;white-space:nowrap;max-width:96%;overflow:hidden;text-overflow:ellipsis;z-index:2}
.cell .furn{font-size:22px;line-height:1}
.cell .furnlabel{font-size:9px;color:#6b5836}
.cell .role{font-size:9.5px;opacity:.85}
.cell.hinted{outline:2px solid #f2c14e;outline-offset:-2px}
.coord{position:absolute;top:3px;left:5px;font-size:9px;color:rgba(74,53,32,.55)}
.chips{user-select:none;-webkit-user-select:none;display:flex;gap:6px;flex-wrap:wrap}
.chip{border:2px solid;border-radius:999px;padding:6px 11px;background:#fffdf6;
color:#4a3520;font-family:inherit;font-size:14px;cursor:pointer}
.chip.sel{background:#f2c14e;color:#241a08;font-weight:bold;box-shadow:0 0 0 3px rgba(242,193,78,.45)}
.chip.placed{opacity:.45}
ol{margin:6px 0;padding-left:22px;font-size:14.5px;line-height:1.6}
.btns{display:flex;gap:10px;margin-top:12px}
button.act{flex:1;padding:13px;border-radius:12px;border:1px solid #f2c14e;
font-family:inherit;font-size:16px;cursor:pointer}
#hintBtn{background:#fffdf6;color:#8a5a12}
#submitBtn{background:#f2c14e;color:#241a08;font-weight:bold}
#result{font-size:15.5px;line-height:1.5;min-height:22px;margin-top:10px;color:#8a5a12}
#log{font-family:ui-monospace,Menlo,monospace;font-size:11.5px;line-height:1.6;
color:#5d6b4a;white-space:pre-wrap;word-break:break-word}
h2{font-size:15px;color:#8a5a12;margin:0 0 8px;letter-spacing:1px;text-transform:uppercase}
.small{font-size:12px;color:#8a6d4a;line-height:1.5}
@keyframes pop{0%{box-shadow:inset 0 0 0 4px #f2c14e}100%{box-shadow:inset 0 0 0 0 transparent}}
.cell.pop{animation:pop .28s ease}
.cell .xmark{font-size:22px;color:#b04a2e;font-weight:bold}
#markBtn{background:#fffdf6;color:#8a6d4a;border:1px solid #d9bd7f;border-radius:999px;
padding:6px 14px;font-family:inherit;font-size:13px;cursor:pointer;margin-top:10px}
#markBtn.on{background:#f2c14e;color:#241a08;font-weight:bold}
@keyframes glowPulse{0%,100%{box-shadow:0 18px 60px rgba(0,0,0,.7)}50%{box-shadow:0 18px 80px rgba(242,193,78,.35)}}
#cover img{animation:glowPulse 3.2s ease-in-out infinite}
@keyframes riseIn{from{opacity:0;transform:translateY(26px) scale(.96)}to{opacity:1;transform:none}}
#winCard{animation:riseIn .45s ease}
</style></head><body><div class="wrap">
<div id="cover" style="position:fixed;inset:0;z-index:50;background:radial-gradient(120% 60% at 50% 0%,#fdf6e3 0%,#f7ecd2 55%,#f1e2c4 100%);display:flex;flex-direction:column;align-items:center;justify-content:center;padding:20px;text-align:center">
<img src="data:image/webp;base64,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" alt="Museum hall at night" style="width:min(760px,100%);height:min(56vh,520px);object-fit:cover;object-position:center;border-radius:16px;border:1px solid rgba(242,193,78,.45);box-shadow:0 18px 60px rgba(0,0,0,.7)">
<div style="letter-spacing:3px;color:#8a6d4a;font-size:12px;margin-top:22px">✦ A DEDUCTION AGENT ✦</div>
<h1 style="font-size:38px;max-width:760px;margin:8px 0 4px;color:#8a5a12">Museum Night Patrol</h1>
<p style="color:#5d4630;font-size:17px;margin:4px 0">Five visitors. True statements.<br><span style="color:#e08a6d;font-weight:bold">One empty display case.</span></p>
<p style="color:#8a6d4a;font-style:italic;margin:8px 0 20px">A personal agent on a Fly.io Sprite — 31 cases in the archive.</p>
<button id="openBtn" style="background:#f2c14e;color:#241a08;font-weight:bold;font-size:18px;border:none;border-radius:14px;padding:15px 0;width:min(420px,100%);cursor:pointer;font-family:inherit">Open Case 1</button>
</div>
<script>document.getElementById('openBtn').onclick=()=>{document.getElementById('cover').remove();window.scrollTo(0,0);};</script>

<div id="brief" style="position:fixed;inset:0;z-index:45;background:#f7ecd2;display:none;flex-direction:column;align-items:center;justify-content:center;padding:20px">
<div style="width:min(640px,100%)">
<div style="letter-spacing:3px;color:#8a6d4a;font-size:12px;text-align:center">✦ CASE BRIEFING ✦</div>
<h2 id="briefTitle" style="font-size:30px;text-transform:none;letter-spacing:0;text-align:center;margin:10px 0"></h2>
<p id="briefStory" style="color:#5d4630;line-height:1.7;font-size:16px"></p>
<div style="border:1px solid #e3cf9f;background:rgba(255,252,244,.85);border-radius:14px;padding:14px 16px;margin:16px 0;color:#5d4630;line-height:1.7;font-size:14.5px">
<b style="color:#8a5a12">How to play</b><br>
· Five visitors, one per row and per column.<br>
· Hatched cells (crate, cabinet, vase…) — nobody stands there. Chairs are fine to sit on.<br>
· Every witness statement is true. Exactly one solution.<br>· Rooms are colored zones — clues name them.<br>
· Tap a visitor, then a room. ✕ Mark mode rules rooms out.<br>
· Hint gives 3 levels of help. When all five are placed, accuse the thief — alone in a room with the owner.
</div>
<p id="briefVisitors" style="color:#8a6d4a;text-align:center;line-height:1.6"></p>
<button id="beginBtn" style="background:#f2c14e;color:#241a08;font-weight:bold;font-size:18px;border:none;border-radius:14px;padding:15px 0;width:100%;cursor:pointer;font-family:inherit;margin-top:14px">Begin investigation</button>
</div></div>
<div id="toast" style="position:fixed;left:50%;top:18%;transform:translate(-50%,-16px);z-index:70;width:min(420px,calc(100vw - 40px));background:#fff3e0;border:1.5px solid #e07a4e;color:#7a3b1e;box-shadow:0 10px 30px rgba(138,90,18,.25);border-radius:14px;padding:16px 18px;font-size:16px;line-height:1.55;text-align:center;box-shadow:0 18px 50px rgba(0,0,0,.65);opacity:0;pointer-events:none;transition:all .25s ease"></div>
<div class="stats">
  <span class="pill">🗂 <b id="date">Case 1</b></span>
  <span class="pill">🗂 solved <b id="streak">0</b></span>
  <span class="pill">💡 hints <b id="hints">0</b></span>
  <span class="pill">🔌 GitHub connector <b id="conn">…</b></span>
  <span class="pill">⏱ <b id="timer">0:00</b></span>
  <span class="pill">⭐ mistakes <b id="mistakes">0</b>/3</span>
</div>
<p id="title" style="color:#8a5a12;font-size:19px;margin:2px 0 10px"></p>
<div class="layout"><div><div class="card"><h2>Witness statements (all true)</h2><ol id="clues"></ol>
<p class="small">One visitor per row and per column. Hatched cells — nobody stands there. The agent verified this case has exactly one solution.</p></div>
<div class="card"><h2>Visitors — tap one, then a room</h2>
  <div class="chips" id="chips"></div>
  <button id="markBtn">✕ Mark mode: tap rooms to rule them out</button>
  <div class="btns">
    <button class="act" id="hintBtn">💡 Hint</button>
    <button class="act" id="submitBtn">Accuse / Submit</button>
  </div>
  <div class="btns">
    <button class="act" id="undoBtn">↩ Undo</button>
    <button class="act" id="eraseBtn">⌫ Erase</button>
    <button class="act" id="checkBtn">✓ Check rows</button>
  </div>
  <div id="result"></div>
</div>
<div class="card"><h2>Agent log</h2><div id="log">…</div></div></div>
<div class="card">
  <h2>Floor plan — tap a visitor, then a room</h2>
  <div class="board" id="board"></div>
</div></div>
</div>
<script>
let C=null, curDate=null, todayDate=null, selected=null, placement={}, hinted={}, marks=new Set(), markMode=false, justPlaced=null, history=[], startAt=null, timerInt=null;
let AC=null;
function tone(f,t0,d,type,g){try{AC=AC||new (window.AudioContext||window.webkitAudioContext)();
  const o=AC.createOscillator(),v=AC.createGain();o.type=type||'sine';o.frequency.value=f;
  v.gain.setValueAtTime(g||.08,AC.currentTime+t0);
  v.gain.exponentialRampToValueAtTime(.001,AC.currentTime+t0+d);
  o.connect(v);v.connect(AC.destination);o.start(AC.currentTime+t0);o.stop(AC.currentTime+t0+d);}catch(e){}}
let toastTimer=null;
function toast(msg){const t=$('toast');t.textContent=msg;
  t.style.opacity='1';t.style.transform='translate(-50%,0)';
  clearTimeout(toastTimer);toastTimer=setTimeout(()=>{t.style.opacity='0';
  t.style.transform='translate(-50%,-16px)';},2800);}
const sfx={select:()=>tone(660,0,.09,'sine',.05),
  place:()=>{tone(523,0,.1,'triangle',.09);tone(784,.06,.14,'triangle',.07);},
  mark:()=>tone(330,0,.07,'square',.03),
  error:()=>tone(196,0,.22,'sawtooth',.05),
  win:()=>[523,659,784,1047].forEach((f,i)=>tone(f,i*.13,.35,'triangle',.09))};
const $=id=>document.getElementById(id);
async function api(path,opts){const r=await fetch(path,opts);return r.json();}
function render(){
  $('date').textContent='Case '+$('briefTitle').dataset.num; $('title').textContent='Case '+$('briefTitle').dataset.num+': '+C.title; $('hints').textContent=C.hints_used;
  $('streak').textContent=C.streak;
  $('clues').innerHTML=C.clues.map(c=>'<li>'+c+'</li>').join('');
  const blocked=new Set(C.blocked.map(b=>b[0]+','+b[1]));
  const hl=new Set();
  if(selected){const my=C.clues.filter(t=>t.includes(selected));
    C.room_defs.forEach((rd,i)=>{if(my.some(t=>t.includes(rd.name)))
      C.rooms.forEach((rm,k)=>{if(rm===i)hl.add(Math.floor(k/5)+','+(k%5));});});
    (C.furniture||[]).forEach(f=>{if(my.some(t=>t.includes(f.label)))hl.add(f.row+','+f.col);});}
  const at={}; for(const n in placement) at[placement[n][0]+','+placement[n][1]]=n;
  let h='';
  for(let r=0;r<5;r++)for(let c=0;c<5;c++){
    const k=r+','+c, name=at[k];
    const v=name?C.visitors.find(x=>x.name===name):null;
    const room=C.rooms?C.rooms[r*5+c]:0, rd=C.room_defs?C.room_defs[room]:{color:'#241c12',name:'',icon:''};
    const same=(rr,cc)=>rr>=0&&rr<5&&cc>=0&&cc<5&&C.rooms&&C.rooms[rr*5+cc]===room;
    const bw=(same(r-1,c)?1:3.5)+'px '+(same(r,c+1)?1:3.5)+'px '+(same(r+1,c)?1:3.5)+'px '+(same(r,c-1)?1:3.5)+'px';
    const firstOfRoom=C.rooms&&C.rooms.indexOf(room)===r*5+c;
    const furn=(C.furniture||[]).find(f=>f.row===r&&f.col===c);
    h+='<button class="cell'+(blocked.has(k)?' blocked':'')+(hinted[name]?' hinted':'')+(hl.has(k)?' hinted':'')+(justPlaced===k?' pop':'')+
       '" data-r="'+r+'" data-c="'+c+'" style="background:'+rd.color+';border-width:'+bw+';border-color:#4a3520">'+
       (blocked.has(k)?'<span class="furn">'+(furn?furn.icon:'🗄️')+'</span><span class="furnlabel">'+(furn?furn.label:'case')+'</span>':marks.has(k)&&!v?'<span class="xmark">✕</span>':v?'<span class="who" style="color:'+v.color+'">'+v.name+
       '</span><span class="role">'+v.role+'</span>':'')+
       (!blocked.has(k)&&!v&&(r*5+c)%7===3?'<span class="furn" style="opacity:.85">🪑</span><span class="furnlabel">chair</span>':'')+
       (firstOfRoom&&!v?'<span class="roomtag">'+rd.icon+' '+rd.name.replace(' Corner','').replace(' Room','').replace(' Vault','').replace(' Nook','').replace(' Lab','').replace(' Court','')+'</span>':'')+'</button>';
  }
  $('board').innerHTML=h;
  document.querySelectorAll('.cell').forEach(el=>el.onclick=()=>tap(+el.dataset.r,+el.dataset.c));
  $('chips').innerHTML=C.visitors.map(v=>
    '<button class="chip'+(selected===v.name?' sel':'')+(placement[v.name]?' placed':'')+
    '" style="border-color:'+v.color+'" data-n="'+v.name+'">'+v.name+' · '+v.role+'</button>').join('');
  document.querySelectorAll('.chip').forEach(el=>el.onclick=()=>{sfx.select();
    selected=(selected===el.dataset.n?null:el.dataset.n); render();
    $('result').textContent=selected?('👉 '+selected+' selected — now tap a room on the floor plan.'):'Pick a visitor chip first, then tap a room.';});
}
function tap(r,c){
  if(C.blocked.some(b=>b[0]===r&&b[1]===c)){sfx.error();toast('🗄 That is a display case — nobody can stand there. Pick an empty room.');return;}
  if(markMode){const k=r+','+c;marks.has(k)?marks.delete(k):marks.add(k);sfx.mark();render();return;}
  const occupant=Object.keys(placement).find(n=>placement[n][0]===r&&placement[n][1]===c);
  if(occupant&&(!selected||selected===occupant)){history.push(JSON.stringify(placement));delete placement[occupant];selected=occupant;render();return;}
  if(!selected){toast('Pick a visitor chip first, then tap a room.');return;}
  history.push(JSON.stringify(placement));
  const prev=placement[selected];
  if(occupant&&prev)placement[occupant]=prev; else if(occupant)delete placement[occupant];
  placement[selected]=[r,c]; marks.delete(r+','+c); justPlaced=r+','+c; sfx.place();
  const clash=Object.keys(placement).find(n=>n!==selected&&(placement[n][0]===r||placement[n][1]===c));
  if(clash){sfx.error();toast('⚠ '+selected+' and '+clash+' share a '+(placement[clash][0]===r?'row':'column')+' — one visitor per row and column.');}
  const next=C.visitors.find(v=>!placement[v.name]);
  selected=next?next.name:null;
  $('result').textContent=next?('👉 '+selected+' selected — now tap a room.'):'All five placed — accuse the thief!';
  render(); setTimeout(()=>justPlaced=null,320);
}
async function refreshStatus(){
  const s=await api('/api/status');
  $('conn').textContent=s.connector.configured?('on · '+s.connector.repo):'local-only';
  $('streak').textContent=(s.solved_dates||[]).length;
  $('log').textContent=s.log.map(e=>e.at.slice(11,19)+'  '+e.msg).join('\\n')||'(quiet night)';
}
$('undoBtn').onclick=()=>{if(!history.length){toast('Nothing to undo.');return;}
  placement=JSON.parse(history.pop());sfx.mark();render();};
$('eraseBtn').onclick=()=>{history.push(JSON.stringify(placement));
  placement={};marks.clear();selected=null;sfx.mark();render();
  $('result').textContent='Board cleared. Pick a visitor chip first.';};
$('checkBtn').onclick=()=>{const seen={};let bad=null;
  for(const n in placement){const[r,c]=placement[n];
    if(seen['r'+r])bad=n+' and '+seen['r'+r]+' share a row';
    if(seen['c'+c])bad=n+' and '+seen['c'+c]+' share a column';
    seen['r'+r]=n;seen['c'+c]=n;}
  if(bad){sfx.error();toast('⚠ '+bad+'.');}
  else toast('✓ No row or column conflicts.');};
$('markBtn').onclick=()=>{markMode=!markMode;sfx.select();
  $('markBtn').className=markMode?'on':'';
  $('markBtn').textContent=markMode?'✕ Mark mode ON — tap rooms to rule out, tap again to undo':'✕ Mark mode: tap rooms to rule them out';
  $('result').textContent=markMode?'✕ Mark mode: tap a room to rule it out. Turn it off to place visitors.':'Place mode: tap a visitor, then a room.';};
$('hintBtn').onclick=async()=>{
  const btn=$('hintBtn');btn.disabled=true;btn.textContent='💡 …';
  let h;try{h=await api('/api/hint',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({date:curDate})});}
  catch(e){btn.disabled=false;btn.textContent='💡 Hint';toast('⚠ The agent is waking up — tap Hint again in a few seconds.');return;}
  btn.disabled=false;btn.textContent='💡 Hint';
  if(h.error){toast('⚠ '+h.error);return;}
  if(h.tier<3){selected=h.visitor;
    $('result').textContent='💡 Hint '+h.tier+'/3: '+h.message+' (tap Hint again for more)';
    render(); refreshStatus(); return;}
  history.push(JSON.stringify(placement));
  placement[h.visitor]=[h.row,h.col]; hinted[h.visitor]=true; C.hints_used=h.hints_used;
  $('result').textContent='💡 Hint 3/3: '+h.visitor+' stood in the '+(C.room_defs?C.room_defs[C.rooms[h.row*5+h.col]].name:'museum')+' — placed for you.';
  render(); refreshStatus();
};
function showWin(r){clearInterval(timerInt);
  const d=document.createElement('div');
  d.style.cssText='position:fixed;inset:0;z-index:60;background:rgba(74,53,32,.55);display:flex;align-items:center;justify-content:center;padding:20px';
  d.innerHTML='<div id="winCard" style="width:min(440px,100%);background:linear-gradient(170deg,#fffdf6,#f7ecd2);border:1px solid #e3cf9f;box-shadow:0 16px 44px rgba(138,90,18,.28);border-radius:18px;padding:28px 24px;text-align:center">'
   +'<div style="font-size:52px">🪞</div>'
   +'<h2 style="font-size:26px;text-transform:none;letter-spacing:0">Case solved!</h2>'
   +'<p style="color:#5d4630;line-height:1.6">'+(r.culprit?r.culprit+' took it — alone with '+C.owner+' when the lights died.':'The exhibit is back in its case.')+'<br>'+('⭐'.repeat(r.stars||0)||'☆')+' · ⏱ '+$('timer').textContent+' · 💡 '+C.hints_used+' hint(s) · mistakes '+r.mistakes+'/3</p>'
   +'<p style="color:#8a6d4a;font-size:13px">'+(r.github_sync&&r.github_sync.synced?'✅ Result written to GitHub via the Sprites connector.':'Result recorded by the agent.')+'<br>The next case is waiting in the archive.</p>'
   +'<button id="nextCase" style="background:#f2c14e;color:#241a08;font-weight:bold;border:1px solid #f2c14e;border-radius:12px;padding:12px 0;width:100%;font-size:16px;cursor:pointer;font-family:inherit;margin-top:8px">Next case →</button>'
   +'<button id="closeWin" style="background:#fffdf6;color:#8a6d4a;border:1px solid #d9bd7f;border-radius:12px;padding:11px 0;width:100%;font-size:15px;cursor:pointer;font-family:inherit;margin-top:8px">Back to the floor plan</button></div>';
  document.body.appendChild(d);
  d.querySelector('#closeWin').onclick=()=>d.remove();
  d.querySelector('#nextCase').onclick=()=>{d.remove();shiftDay(curDate===todayDate?-1:1);};
}
function pickCulprit(){return new Promise(res=>{
  const d=document.createElement('div');
  d.style.cssText='position:fixed;inset:0;z-index:65;background:rgba(74,53,32,.55);display:flex;align-items:center;justify-content:center;padding:20px';
  d.innerHTML='<div style="width:min(440px,100%);background:#fffdf6;border:1px solid #e3cf9f;border-radius:18px;padding:24px;text-align:center">'
   +'<h2 style="font-size:22px;text-transform:none;letter-spacing:0">Who is the thief?</h2>'
   +'<p style="color:#5d4630;line-height:1.6">The thief was alone in a room with <b>'+C.owner+'</b>, the owner. Accuse one visitor:</p>'
   +C.visitors.filter(v=>v.name!==C.owner).map(v=>'<button data-n="'+v.name+'" style="display:block;width:100%;margin:8px 0;padding:12px;border-radius:12px;border:2px solid '+v.color+';background:#fffdf6;font-family:inherit;font-size:16px;cursor:pointer">'+v.name+' · '+v.role+'</button>').join('')
   +'<button data-n="" style="background:transparent;border:none;color:#8a6d4a;font-family:inherit;cursor:pointer;margin-top:6px">Not yet — back to the floor plan</button></div>';
  document.body.appendChild(d);
  d.querySelectorAll('button').forEach(b=>b.onclick=()=>{d.remove();res(b.dataset.n||null);});
});}
$('submitBtn').onclick=async()=>{
  const names=Object.keys(placement);
  if(names.length<5){sfx.error();toast('⚠ Place all 5 visitors first — '+names.length+'/5 placed. Tap a visitor chip, then a room.');return;}
  const seenR={},seenC={};let clash=null;
  for(const n of names){const[r,c]=placement[n];
    if(seenR[r])clash=n+' and '+seenR[r]+' share a row';
    if(seenC[c])clash=n+' and '+seenC[c]+' share a column';
    seenR[r]=n;seenC[c]=n;}
  if(clash){sfx.error();toast('⚠ '+clash+' — one visitor per row and column. Move one of them to an empty row/column.');return;}
  const culprit=await pickCulprit(); if(!culprit)return;
  $('result').textContent='🔦 Checking your placement…';
  const r=await api('/api/submit',{method:'POST',headers:{'Content-Type':'application/json'},
    body:JSON.stringify({placement,date:curDate,culprit})});
  if(r.error){toast('⚠ '+r.error);return;}
  C.streak=r.streak;
  $('mistakes').textContent=r.mistakes;
  if(r.solved){sfx.win();showWin(r);}else{sfx.error();
    toast(r.correct===5?'🔦 Everyone is placed right — but that is not the thief. The thief was alone with '+C.owner+'.'
      :'🔦 '+r.correct+'/5 visitors are correctly placed. Mistake '+r.mistakes+'/3 — keep deducing.');}
  $('result').textContent=r.solved
    ?'🎉 Case solved! Streak '+r.streak+'. '+(r.github_sync
      ?(r.github_sync.synced?'Result written to GitHub via the Sprites connector.'
        :'GitHub sync: '+r.github_sync.mode+' — '+(r.github_sync.reason||''))
      :'Already on record.')
    :'🔦 '+r.correct+'/5 visitors are correctly placed. Keep deducing.';
  render(); refreshStatus();
};
async function loadCase(d){
  curDate=d; placement={}; hinted={}; marks=new Set(); selected=null;
  C=await api('/api/today?date='+d);
  for(const n in (C.hinted||{})){placement[n]=C.hinted[n];hinted[n]=true;}
  const num=Math.round((new Date(todayDate)-new Date(d))/86400000)+1;
    $('briefTitle').dataset.num=num;
  $('result').textContent=C.solved_today?'✅ This case is already solved.':'';
  $('briefTitle').textContent='Case '+$('briefTitle').dataset.num+': '+C.title;
  $('briefStory').textContent=C.story;
  $('briefVisitors').textContent='Inside that night: '+C.visitors.map(v=>v.name+' · '+v.role).join('  /  ');
  $('brief').style.display='flex';
  render(); refreshStatus();
}
function shiftDay(n){const d=new Date(curDate+'T12:00:00');d.setDate(d.getDate()+n);
  const iso=d.toISOString().slice(0,10);
  const floor=new Date(todayDate+'T12:00:00');floor.setDate(floor.getDate()-30);
  if(iso>todayDate){$('result').textContent="🗂 That was the latest case. The archive holds 31 cases.";return;}
  if(iso<floor.toISOString().slice(0,10)){$('result').textContent='🗂 You have reached the last case in the archive.';return;}
  sfx.select(); loadCase(iso);}
$('beginBtn').onclick=()=>{sfx.select();$('brief').style.display='none';window.scrollTo(0,0);
  startAt=Date.now();clearInterval(timerInt);
  timerInt=setInterval(()=>{const sec=Math.floor((Date.now()-startAt)/1000);
    $('timer').textContent=Math.floor(sec/60)+':'+String(sec%60).padStart(2,'0');},1000);};
(async()=>{const st=await api('/api/status');todayDate=st.today;await loadCase(todayDate);})();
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
                self._json(action_submit(d, body.get("placement") or {}, body.get("culprit")))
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
