#!/bin/sh
# Run INSIDE the Sprite (Sprites 2), from the repo directory, AFTER:
#   1. Suran created the Fly.io account/org and the Sprite (e.g. museum-agent)
#   2. Suran added the GitHub connector in the dashboard
#      (org -> Connectors -> Add connection -> GitHub -> OAuth approve)
#      and set its Name Prefix to: museum-
#   3. This repo was copied into the Sprite (fly sprites / scp)
#
# Fill these three in first (gateway URL is on the connector detail page,
# or run: sprite-env connectors find github):
export GITHUB_GATEWAY_URL="http://sprite.internal/v1/gateway/github/REPLACE_CONNECTION_ID"
export GITHUB_REPO="REPLACE_OWNER/museum-night-agent"
export CASE_SALT="REPLACE_WITH_A_SECRET_ONLY_ON_THE_SPRITE"
export PORT=8080

# Sanity: agent + tests work in this environment (stdlib only)
python3 test_agent.py || exit 1

# Register as the Sprite's main web service (name "http", port 8080).
# NOTE: confirm exact flags first with `sprite-env service register --help`
# inside the Sprite (docs: https://docs.fly.io/sprites/quickstart);
# adjust the line below if the CLI differs - do not guess blindly.
# The service URL is private by default; making it public is a separate
# step Suran approves (dashboard service URL settings, or flyctl) -
# see PLAN-CHECKLIST.md. Do not expose it before that approval.
sprite-env service register http --port 8080 -- \
  sh -c "cd \"$(pwd)\" && GITHUB_GATEWAY_URL=$GITHUB_GATEWAY_URL GITHUB_REPO=$GITHUB_REPO CASE_SALT=$CASE_SALT PORT=8080 exec python3 agent.py"

echo "Registered. Check status with: sprite-env services list"
echo "Then verify: curl localhost:8080/healthz && curl localhost:8080/api/status"
