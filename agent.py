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

const AVATARS=["data:image/webp;base64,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", "data:image/webp;base64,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", "data:image/webp;base64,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", "data:image/webp;base64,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", "data:image/webp;base64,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", "data:image/webp;base64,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", "data:image/webp;base64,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", "data:image/webp;base64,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"];
const ICONS={"crate": "data:image/webp;base64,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", "cabinet": "data:image/webp;base64,UklGRmoJAABXRUJQVlA4IF4JAACQKACdASp4ALQAPmEskkYkIqGhKbnqwIAMCWcA1XUdkaEYuRX4/9RoaOeS9G0No/LNVpIl4j3N5+v5XwX+RaczpR6BHdziW+yOwJmV/qf0zfW/BENYulGKAh+dKMT1fYVaMj2sroxfD4Ad5VPYn2FqJBWl8vOEanqTFo+AqQbReBBcPzfWpSyQRXmnRaytHUe1I2L4rNcl2E3cZMHw8Kr2MBijkLjveNHUerNFoeILq1AFWU/Lmjoo52NiW2zPXcllbFuO5OldCI01skhb2LpVINHuH312slURq46O8HNcqhQZqj4mga3QGvM4zml2nLWx7lkOQqNQzdKxTBZIPO9sHNTWo5k+/DhvrOhnSJgu9vvcUfa97nzzzcKAvXeDtDru70yrTx/WGAUkIfkyKq9NqAK6X7dCTB693rv5sBd1omjZfhUtOg63i8SlE4AA/vz0AAAANj/j0n+R0JYPoub0A4KxAhveYXHkTgI+Oz1jKe8c59crsEqxHSyv2fiPhdD7tyXzLSv623zyjJdDmthEJZdPTIVbMjZ9wp1NbudN+ZDrV3lBisWHbDtZptm3gLDI092YWIDPlj74v8RvH5QRy2HDnNNKfzqX/cIJj6t8dOIPkOhuaayseeyA2Iu9oPcJRn9zKyKSN0ZO7lvln0t72R85809ddFDg7kJ+Ko3wLw1jL9aVOwTKbQZj6EeD04LZKbky6tN3W8r9fxIC22vxY72Q2+Nn7aHA+DFK8zSRpHk/ZN/qRiMiGjAMURnEoWKSBJPG/ceSMO9W1XuhUZg+00i6J3LZvn5NSMkuiRAqJnchH+0L7GG62dTxY47MHa+Z4hm0UKB2CEZZ+eKqfcnYUu4dmEalU+8FQStOgxQ5jJhqxzYSlFVeej1d0D1V1zNfM37WIS/1CLsj9yZBysS4h5LJDuZbFzs0DD2Wno5J3dHwkJhlPSwBcrKgPbnHGzT52NYqOt3Fmh6/k+0AHpyb8CksQHcyfk4Yl/kNUhQDD64gaEXGr+qy7hJsHwPcOjdJiNUOjDOl0LY1NOXHiKLl/ncbK+Nq4exDZxnBdaKEcK/doOBDYRwRh4/1JvAk07OOf56tw3Qeyi5Mdh8ixRoH73Rffzh+lzMZQj6Aoh5Lp/TPgop1XA0T0/YAfizzYXqfIJQ+DmZLMgXI6KBETHv4Q8n4rukzybvy3By4k9s1SMWADp8P3DYJeN1fR1qbgpRo+pFvcnaLJL1yvU1HT9c2IHJvms2U0oPsRrLeMANa69x902ds+oF0AHsWDiWXsd2qqXrcZykV8otkjSL4ETbBo/wf/MDURjU3XYlt5cOnSgzdTN/1UERL31OO8lVMJBY60pdclRmyorfVBg2WXEvcNeYuO6KfvXN90HetDrL2Y3DTIpLBcFQW82JkGZqbTIhkDhWltldZmhz3gLWf3qBua0CDJxLWiVx52rM3I3cPK+GrKY9UGZXQm64i2AhXR9P6kR0t4ivdp28IV3jfeMA7we2flFI+Av7/tCgpsR76+6jFMPfYiMwM1wEi9XiDKlPLThxihj94eF+P+y+DCGRTimToQPyyPV+wRjUyouVYDogm60oFquPDR4gR0BlqaB7mv8SurF5IstvnzRKgGHNfs2e63VrrbC7LBjiybQMNky6ZmS0ZcTnz7ht2tfXaePiVj8Zy6edaJlp4rMBl7+wHLznJ15EfM5RZ70u6+PCqqOhR/Xsx1rski6bihgh97F4Wea5lCWygyoxgYhmFH1DEIn8ca3mPi5LwXCfYXNOsM8pjqeZJpr8LFK2o77OvqWo77Cvc81hZBQB2PRJGsH9pKkKyEquiiYGsvpxCOuW4VQKfhdjh4b2Pwbqr6gr25qkFSPs+tkxxkGswsMuj3MOqwit+ZxRGBVG9XgWHjz68TnsKNS/qjasp4gYr3j3HfV2n5YRvHKqJXSVv3AK2it2CROMoHxeUVsk2cnI7fybxWVt8rqATN6e1bma/wUo+hhKdTMt1AX8jE4YNvKxtFiYOWqtk2QOteBVoQ0oqR6RpGs4PewuA0ktB3nQvZSCYENFLg3RJHbSdOG3ZrJq8kZ1aOXDeP0Q7zJZYbMncQCUAo0PY7irPNviv+Cm3S0qBk5wqXm2VQ9wLvBqbJ9i3aN2Empsaqm6wk6d7pBCRgLkrwnnzlzU8USZCn4bbc4Saxt08V0eAtLB7Gx7JVG3i6leBsWJY8JbsEQmRcktf6U+sKDQx9uQ4O0dv4/vevgnzE4T248tUaivri5AmLbIk1EHxBeHsLRxbtBA1fmH54muxGvU4OE6wQ/1fEOJATyCQxUL0xQCrknxX04ha1uGKrEhXBgZi+xuG1JX5pHn3rY4cGnaSvOJHYx4W4JTQv6kfT80PP1a0aOk5a7E253z5kK1grkUVsZoVTJxgQPRT3iLUSHLhe1QWFPqqVeP3pAnGB95oj1cnQ7icNrkc0tiCOEewHBG+b6dfJL5bj6R13LnEiMIjSwy5aq4OHbwAv0GLNfoisypNmgyfCkxF0AaFmqL+BkxDQkx+SGRfzSN7uFf3BtxadYgiOT/6ck8y+994mUVRTDUa3Ytq1tczNXuEFcF82LV0h0z5fkIGZHE9/4PvroPrAvNfHcPpJsiXJQZnjDoFzXgCsoKQNSgqP7ZIhf1+uvK1GlrPXk6tICWsWkkVObQtokpZIx+zzkgpG4t7w4f8Bd78L5MfIqmKXlkTrqBc0t7Y4DZ0dpj2gTcSwOpUOHB5MR7RAK4W1aIgO49usLEvF83mgqaRSbyLlwIh0MKpFYBvT6yS6rBRzxdQCGfI6hUj3xza4X+DLLCLcZOszMOV5+FST9cy18RfIWlF6D5X4cEdfuRWc0gVYjg8CPA1qR1eb94uhGvgMykIQsrVuQdPrpM6gNEhNPI4IuJFwD751bgQfpE8yqKNxW/XpDahbksbV0gLxqr2vnP2qKbImp1gZqt3SfdR2VO2JnX61zisc7s3zgl4xLfdng+ojvPvY0lTFG11h+ECLYFItqK/EZqSG76YiIPkH6+W2PteHeB2/M972YP8n4mHzSsy+Gh/RlqVhxMSo0/5nutaTGMEMRzl2QIwQ0h+t5JPFbBw6V8Xm4k8MBtcNEFW33Bs88qNwu3QZymzenL6vR9IZ2++Xjp9BQdbDrLn1L4xVbV1L+Z+hu5l1S47HfYwd0KXuZ00YuPZbM2DAARKnMcIAAAA", "mirror stand": "data:image/webp;base64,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", "vase": "data:image/webp;base64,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", "candelabra": "data:image/webp;base64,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", "chair": "data:image/webp;base64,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", "case": "data:image/webp;base64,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", "magnifier": "data:image/webp;base64,UklGRiQFAABXRUJQVlA4IBgFAABwGgCdASp4ALQAPmEulUekIiIhJHO44IAMCWdu3V+QmKM2MqjHf/1ZPUdtqPMr5xtlGzL2W13TJM9p4ZYq+GYeO76U9g79Z/S59gH7X+zl+3YxOLGxAxUFPPRCH/Qx/9w4trkVxUqKpOVIw+nU/qEHKrm43imqHnRVgJtfKd1kD3uXrEsHib7G4mtTyxCucWttC1ubeJZ90dd0dB4W63MkjErwoRbEb3TWfSAFBQjilKgrm3SVprKpaQsZkDM1KT/FcgD7hwdXhqgCXcC0c31IJJsQyXIUWkmlBT4IAP78qAJ5oM2WY4gXvIKzmAO59Mb8vWZ6wPHh619xkPc+zvHmcsQvWf18e2EFbqGlDvRZJAHHZlMnLVnf5ZNQ9FLjFwX8mkvbqgDmmhtd2Ni5ztk0crKPWFo1o825gWJ0uQc2i1LispmnuBGLBamnV8AQwdMdvokqozUiVOZ/zOJCoLqSFTNDD5X0RDY/fgZrpn4TIrTzau2ZhlcGLH1vLWd72d1E/w5lWsG0Amt+zkay3YLdiV87Lv+XPBRPlbGdjdAMRfG1CkjaoPwsBZ6ShJT1OQtbbtlWRGHUEUwZM70IBhvdKg79aAjo2P+NkadHK7pq7QUueEHzXhRLOBJnJVGHW3Mq1GGcfo81sI0aPFCa0hAmz8pxajZFbtNntnNeegNBcxXRee7Z9WTr0tChvegXIf2xafInUokLqLTPyaGla3AcDrsMz/BwBqTP9ZKeD3BmO6VKt+VWcwKS43R/8kee5SJ6Zlu/7DfqbIXL3qlJ5u0BuGnmxNxEfywnns2qYbYyu25OmJ6ex/j8x4H4br4gt8XjzW4yY8d1UCFZlepRp1TQlYTe+jZbVASvMZDEDN1kf6ulurfwGB0q+Mlp3IRLDShWA6D8L5esLfWhNpckuO1etVL8IiMLRqrkADFTLZfwvTSDYIp9r57hkucMXSuM+zaE+YdnKCJolHFlm+1L5GIKz/o6tQWpy7fvkCTsnmRzeZZK/vosQPUW6Wy6rzeFY2mDhMQtWTZnQIQNSWEYo/wVErB/x3o95we1UzTDMpPIJX3ibXhGrvH5KQxLCIguEpgY2SBt4/Bo5ZoHfOLAqup1shMcO+ReZEQxCx/b//qnZe7OJrq1Te3VU5tKiwoErgZMbMMiSYD08wYu7Iwawe3WC2kfWdJNG8h3er1bS9IAK+sT3tziJvEUKEfablv4wdnfdMWhLXK0a2groegfkkZ+qFdt23/JLe7oqT4B3ro42Wlz8Lv7d5EykZ1s8Wf89jtWbwyst1osX7Btm1maBm2JFM61YUA93tQ2819F7pFC3zOL9x66LI2AceingKCLINEnZzuXNNprd0TXdiJVfEx2S+v5drcFrZWsEqnHXMR5wFrJneuVcvywnKp2Rh7Mubzze1XTB77c7jPNyccDxU6VomNtvL5JaxYfxt24k+ZXdDWn4QBZa0KsoJFVjcU466s4Wp0gJBfKrttcFXHonyvqxdBYQYbf/eYLE3vNve7G1swzfUPr+mwe9f6TsTv9kPqQs00p6xTWOnca8ct82r194oZl2puYUp5sJLOrLTQnUiFZ5XrnmDz+kuXXLccluVQuDGyHW+8HfjDod2bOFXjW4LtyzXbrIsPGPJHITor8fzY28N3v3+bRsTmt3Ob+r3VlyNbSHLIHbbVbFjwl3EbvnF1UctZCmOxEyafU2KgPrn1yhsXH9oa9eAESmZNnTEAAAG71bjgAAA=="};
function avatarOf(n){let h=0;for(const ch of n)h=(h*31+ch.charCodeAt(0))%8;return AVATARS[h];}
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
       (blocked.has(k)?'<img src="'+(ICONS[furn?furn.label:'case']||ICONS.case)+'" style="width:56px;height:56px;object-fit:contain\">'+'<span class="furnlabel">'+(furn?furn.label:'case')+'</span>':marks.has(k)&&!v?'<span class="xmark">✕</span>':v?'<img src="'+avatarOf(v.name)+'" style="width:52px;height:52px;object-fit:cover;border-radius:50%;border:2px solid '+v.color+'"><span class="who" style="color:'+v.color+'">'+v.name+'</span>':'')+
       (!blocked.has(k)&&!v&&(r*5+c)%7===3?'<img src="'+ICONS.chair+'" style="width:48px;height:48px;object-fit:contain;opacity:.9\">'+'<span class="furnlabel">chair</span>':'')+
       (firstOfRoom&&!v?'<span class="roomtag">'+rd.icon+' '+rd.name.replace(' Corner','').replace(' Room','').replace(' Vault','').replace(' Nook','').replace(' Lab','').replace(' Court','')+'</span>':'')+'</button>';
  }
  $('board').innerHTML=h;
  document.querySelectorAll('.cell').forEach(el=>el.onclick=()=>tap(+el.dataset.r,+el.dataset.c));
  $('chips').innerHTML=C.visitors.map(v=>
    '<button class="chip'+(selected===v.name?' sel':'')+(placement[v.name]?' placed':'')+
    '" style="border-color:'+v.color+';display:inline-flex;align-items:center;gap:7px" data-n="'+v.name+'"><img src="'+avatarOf(v.name)+'" style="width:30px;height:30px;border-radius:50%;object-fit:cover">'+v.name+' · '+v.role+'</button>').join('');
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
