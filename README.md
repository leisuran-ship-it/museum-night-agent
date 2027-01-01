# Museum Night Patrol — Deduction Agent

A personal agent that lives on a [Fly.io Sprite](https://docs.fly.io/sprites/quickstart).
It serves a mobile-first deduction game with a linear level
progression (Tutorial, then Levels 1-5 of rising difficulty), gives
hints, judges your placement, tracks your progress — and, when you crack the case, writes the result into
this GitHub repo **through the Sprites connector gateway**, so the Sprite
never holds a GitHub token.

Built during Fly.io Hack-mas (2026-12-26 – 2027-01-01).

## The daily case

At closing time the lights cut out for ninety seconds and an exhibit
vanishes. Five people were still inside, each alone in a different row
and a different column of the 5×5 floor plan; nobody could stand on a
display case. Witness statements (all true) are your clues — place all
five visitors where they stood.

- **Deterministic per date**: the case is generated from the date, so
  everyone who opens the agent that day gets the same case.
- **Solver-verified unique**: clues are added greedily until a brute-force
  solver proves exactly one placement satisfies them all (typically 6–8
  clues). No ambiguous cases, ever.
- **Answers never leave the agent**: the API returns clues and the floor
  plan only. Judging returns *how many* visitors are correctly placed,
  never *which* ones.
- **Hints** reveal one visitor's true cell at a time and are counted.
- **Streak** counts consecutive solved days and survives restarts
  (state is a JSON file on the Sprite's persistent disk).

## How the GitHub connector is really used

The agent uses the **GitHub Sprites connector** (OAuth; the credential is
stored by Sprites, encrypted, in the organization). On a solve, the agent
calls the connector gateway — no `Authorization` header, the gateway
identifies the calling Sprite and attaches the stored credential:

```
# Sprites 2 gateway base (Sprites 1: https://api.sprites.dev/v1/gateway/...)
GITHUB_GATEWAY_URL=http://sprite.internal/v1/gateway/github/<connection_id>
GITHUB_REPO=<owner>/museum-night-agent

# What the agent does on a solve (GitHub Contents API, via the gateway):
GET  $GITHUB_GATEWAY_URL/repos/$GITHUB_REPO/contents/results/<date>.json   # sha, if it exists
PUT  $GITHUB_GATEWAY_URL/repos/$GITHUB_REPO/contents/results/<date>.json   # create/update
```

The committed `results/<date>.json` records the case title, hints used,
attempts, and solve time — a public, append-only trophy log written by the
agent itself. If the connector env vars are unset, the agent runs
**local-only** and says so in `/api/status` and on the demo page; it never
fakes a sync.

## Run it locally

```sh
python3 agent.py            # http://localhost:8080  (PORT env to override)
python3 test_agent.py       # 33 checks: generation, judging, hints,
                            # HTTP API, gateway sync against a local mock
```

Python 3 standard library only — nothing to install.

## Run it on a Sprite

1. Create a Sprite (new organizations start on Sprites 2), e.g. named
   `museum-agent`, and copy this repo into it (`fly sprites` / `scp`).
2. In the Fly dashboard, open your organization → **Connectors** →
   **Add connection** → **GitHub**, approve the OAuth consent screen.
   On the connector's detail page, set **Name Prefix** to `museum-` so
   only this Sprite may use it, and note the gateway URL shown there
   (or run `sprite-env connectors find github` inside the Sprite).
3. Start the agent as the Sprite's `http` service on port 8080 with the
   connector env vars — see `sprite-setup.sh` for the exact commands —
   then make the `http` service URL public so the demo link opens for
   anyone.
4. Optional but recommended: set `CASE_SALT` to a secret value **only on
   the Sprite**. The generator is public; the salt keeps tomorrow's
   answer from being pre-computed from this code.

## API

| Endpoint | What it does |
|---|---|
| `GET /` | Mobile-first demo page |
| `GET /api/today` | Today's case (no solution). `?date=YYYY-MM-DD` for other days |
| `POST /api/hint` | Reveal one visitor's true cell (counted, never repeats) |
| `POST /api/submit` | Judge `{placement: {name: [row, col]}}`; on a solve, syncs to GitHub |
| `GET /api/status` | Streak, solved dates, connector mode, agent log |
| `GET /healthz` | Liveness |

## What's in this repo (and what isn't)

Public: the generator, solver, judging, demo page, tests, and the
`results/` files the agent writes. Not public: any pre-written case bank
(there is none — cases are generated), the `CASE_SALT`, streak state
(`data/` is gitignored), and any credential (the connector holds it;
the Sprite never sees it).

## Architecture

One file, `agent.py`: seeded case generator + exhaustive solver
(5! × 5! placements), clue pool with giveaway-weighted greedy selection,
JSON state on disk, connector-gateway sync, and the demo page as inline
HTML/CSS/JS. `test_agent.py` covers it end to end, including the gateway
create/update (sha) flow against a shape-compatible mock.
