#!/usr/bin/env bash
# Job-started hook for the temporary burst runners (SPEC/CI.md § Runners).
# Installed root-owned on the runner host and named by
# ACTIONS_RUNNER_HOOK_JOB_STARTED, so a workflow cannot edit or skip it.
# A non-zero exit fails the job before any workflow step runs.
set -euo pipefail
allow_repo="kim-em/hex-dev"
allow_users=" kim-em "
fail() { echo "burst-runner guard: refusing job: $*" >&2; exit 1; }
allowed_user() { [[ "$allow_users" == *" $1 "* ]]; }

[[ "${GITHUB_REPOSITORY:-}" == "$allow_repo" ]] || fail "repository ${GITHUB_REPOSITORY:-unset}"
allowed_user "${GITHUB_ACTOR:-}" || fail "actor ${GITHUB_ACTOR:-unset}"
# A re-run keeps the original actor; the person who started it is the
# triggering actor, which must be present and allowed.
[[ -n "${GITHUB_TRIGGERING_ACTOR:-}" ]] || fail "missing triggering actor"
allowed_user "$GITHUB_TRIGGERING_ACTOR" || fail "triggering actor $GITHUB_TRIGGERING_ACTOR"
case "${GITHUB_EVENT_NAME:-}" in
  pull_request)
    head=$(jq -r '.pull_request.head.repo.full_name // ""' "$GITHUB_EVENT_PATH")
    author=$(jq -r '.pull_request.user.login // ""' "$GITHUB_EVENT_PATH")
    [[ "$head" == "$allow_repo" ]] || fail "pull request head repository $head"
    allowed_user "$author" || fail "pull request author $author"
    ;;
  push)
    # Only pushes to main: that content has already been merged.
    [[ "${GITHUB_REF:-}" == refs/heads/main ]] || fail "push to ${GITHUB_REF:-unset}"
    ;;
  *) fail "event ${GITHUB_EVENT_NAME:-unset}" ;;
esac
echo "burst-runner guard: accepted ${GITHUB_EVENT_NAME} by ${GITHUB_ACTOR} on ${GITHUB_REF:-}"
