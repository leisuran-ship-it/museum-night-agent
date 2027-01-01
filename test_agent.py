#!/usr/bin/env python3
"""Self-tests for the Museum Night Patrol agent. Run: python3 test_agent.py
Uses a temp DATA_DIR and a local mock of the Sprites connector gateway
(shape-compatible with the GitHub Contents API) - no network, no account.
The mock proves the sync code path; it is NOT a real GitHub write.
"""
import base64
import json
import os
import tempfile
import threading
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

os.environ["DATA_DIR"] = tempfile.mkdtemp(prefix="museum-test-")
os.environ.pop("GITHUB_GATEWAY_URL", None)
os.environ.pop("GITHUB_REPO", None)

import agent  # noqa: E402

PASS = []


def check(name, cond):
    PASS.append((name, bool(cond)))
    print(("PASS " if cond else "FAIL ") + name)
    assert cond, name


# --- generation: deterministic, unique, legal -----------------------------
c1 = agent.generate_case("2027-01-01")
c2 = agent.generate_case("2027-01-01")
check("same date -> identical case", c1["clues"] == c2["clues"]
      and c1["_solution"] == c2["_solution"] and c1["blocked"] == c2["blocked"])
check("different date -> different case",
      agent.generate_case("2027-01-02")["clues"] != c1["clues"])
for d in ["2027-01-01", "2027-03-14", "2027-11-30"]:
    c = agent.generate_case(d)
    check(f"{d} unique solution",
          agent.count_solutions(c["blocked"], c["_clue_objs"], cap=2) == 1)
    check(f"{d} solution satisfies clues",
          all(agent._clue_holds(cl, c["_solution"]) for cl in c["_clue_objs"]))
    check(f"{d} nobody on a display case",
          not any(tuple(b) in c["_solution"] for b in c["blocked"]))
    check(f"{d} one per row/col",
          len({r for r, _ in c["_solution"]}) == 5
          and len({col for _, col in c["_solution"]}) == 5)
check("public case leaks no solution",
      "_solution" not in agent.public_case(c1)
      and "_clue_objs" not in agent.public_case(c1))
check("salt changes the case",
      agent.generate_case("2027-01-01", salt="s3cret")["clues"] != c1["clues"])

# --- judging / hints / streak (core actions) -------------------------------
names = [v["name"] for v in c1["visitors"]]
good = {n: list(c1["_solution"][i]) for i, n in enumerate(names)}
r = agent.action_submit("2027-01-01", good, c1["_culprit"])
check("correct placement solves", r["solved"] and r["correct"] == 5)
check("unconfigured connector -> honest local-only",
      r["github_sync"]["mode"] == "local-only" and not r["github_sync"]["synced"])
r = agent.action_submit("2027-01-01", good, c1["_culprit"])
check("re-submit flagged already_solved", r["already_solved"])

c3 = agent.generate_case("2027-01-03")
names3 = [v["name"] for v in c3["visitors"]]
# first legal placement that is not the solution
wrong_pos = next(p for p in agent.all_placements(c3["blocked"])
                 if [tuple(x) for x in p] != c3["_solution"])
wrong = {n: list(wrong_pos[i]) for i, n in enumerate(names3)}
r = agent.action_submit("2027-01-03", wrong)
check("wrong placement does not solve", not r["solved"] and r["correct"] < 5)
check("illegal placement rejected",
      "error" in agent.action_submit("2027-01-03", {names3[0]: [0, 0]}))

h1 = agent.action_hint("2027-01-03")
h2 = agent.action_hint("2027-01-03")
h3 = agent.action_hint("2027-01-03")
check("hint tiers escalate then reveal true cell",
      h1["tier"] == 1 and h2["tier"] == 2 and h3["tier"] == 3
      and [h3["row"], h3["col"]] == list(
          c3["_solution"][names3.index(h3["visitor"])]))
st = agent.action_status()
check("status reports local-only + solved date",
      st["connector"]["mode"] == "local-only"
      and "2027-01-01" in st["solved_dates"])

# --- GitHub sync through a mock connector gateway --------------------------
received = {}


class MockGateway(BaseHTTPRequestHandler):
    def _reply(self, code, obj):
        body = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if "2027-01-04" in self.path:  # existing file -> sha flow
            self._reply(200, {"sha": "abc123"})
        else:
            self._reply(404, {"message": "Not Found"})

    def do_PUT(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        received[self.path] = body
        check("gateway call carries NO Authorization header",
              self.headers.get("Authorization") is None)
        self._reply(201, {"content": {"html_url": "https://example.invalid/x"}})

    def log_message(self, *a):
        pass


mock = ThreadingHTTPServer(("127.0.0.1", 0), MockGateway)
threading.Thread(target=mock.serve_forever, daemon=True).start()
os.environ["GITHUB_GATEWAY_URL"] = (
    f"http://127.0.0.1:{mock.server_address[1]}/v1/gateway/github/conn_test")
os.environ["GITHUB_REPO"] = "someone/museum-night-agent"

sync = agent.sync_result_to_github("2027-01-05", {"date": "2027-01-05"})
check("sync creates results file via gateway", sync["synced"] and sync["url"])
put = received["/v1/gateway/github/conn_test/repos/someone/"
               "museum-night-agent/contents/results/2027-01-05.json"]
check("PUT body is base64 JSON, no sha on create",
      json.loads(base64.b64decode(put["content"]))["date"] == "2027-01-05"
      and "sha" not in put)
sync = agent.sync_result_to_github("2027-01-04", {"date": "2027-01-04"})
put = received["/v1/gateway/github/conn_test/repos/someone/"
               "museum-night-agent/contents/results/2027-01-04.json"]
check("sync updates existing file with sha", sync["synced"] and put["sha"] == "abc123")
mock.shutdown()
os.environ.pop("GITHUB_GATEWAY_URL"); os.environ.pop("GITHUB_REPO")

# --- HTTP end-to-end --------------------------------------------------------
server = ThreadingHTTPServer(("127.0.0.1", 0), agent.Handler)
threading.Thread(target=server.serve_forever, daemon=True).start()
base = f"http://127.0.0.1:{server.server_address[1]}"


def get(path):
    with urllib.request.urlopen(base + path, timeout=5) as resp:
        return resp.status, resp.read().decode()


def post(path, obj):
    req = urllib.request.Request(base + path, method="POST",
                                 data=json.dumps(obj).encode(),
                                 headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=5) as resp:
        return json.loads(resp.read())


code, html = get("/")
check("GET / serves demo page", code == 200 and "Museum Night Patrol" in html)
code, body = get("/api/today?date=2027-01-01")
today = json.loads(body)
check("GET /api/today shape, no solution",
      len(today["visitors"]) == 5 and len(today["clues"]) >= 5
      and "_solution" not in today)
check("GET /api/status ok", json.loads(get("/api/status")[1])["agent"]
      .startswith("Museum Night Patrol"))
check("POST /api/hint ok", "visitor" in post("/api/hint", {"date": "2027-01-06"}))
check("POST /api/submit rejects partial",
      "error" in post("/api/submit", {"date": "2027-01-06", "placement": {}}))
server.shutdown()

print(f"\n{sum(1 for _, ok in PASS if ok)}/{len(PASS)} checks passed")
