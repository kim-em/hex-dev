#!/usr/bin/env bash
# Admission controller for the burst runners (SPEC/CI.md § Runners).
# Every minute: cancel any queued run whose jobs request hex-burst but which
# is neither a same-repository pull request by kim-em nor kim-em's push to
# this repository's main; launch one single-job host
# per remaining queued hex-burst job, up to CAP hosts in total; terminate
# hosts older than MAX_HOURS. Hosts are only created for admitted jobs.
# Usage: HEX_BURST_ACCOUNT=<id> supervise.sh CAP [INSTANCE_TYPE] [MAX_HOURS]
set -uo pipefail
cap=${1:?cap}; itype=${2:-c7i.4xlarge}; max_hours=${3:-6}
here=$(cd "$(dirname "$0")" && pwd)
repo=kim-em/hex-dev; tag=hex-burst-runner
account=$(aws sts get-caller-identity --query Account --output text) || exit 1
[[ "$account" == "${HEX_BURST_ACCOUNT:?set HEX_BURST_ACCOUNT}" ]] || { echo "wrong AWS account $account" >&2; exit 1; }
log() { echo "$(date -u +%FT%TZ) $*"; }
while true; do
  now=$(date +%s)
  hosts=$(aws ec2 describe-instances --filters Name=tag:Name,Values=$tag Name=instance-state-name,Values=pending,running \
    --query 'Reservations[].Instances[].[InstanceId,LaunchTime]' --output text) || { log "describe failed"; sleep 60; continue; }
  live=0
  while read -r id launched; do
    [[ -z "${id:-}" ]] && continue
    live=$((live + 1))
    if (( now - $(date -d "$launched" +%s) > max_hours * 3600 )); then
      log "expiring $id"; aws ec2 terminate-instances --instance-ids "$id" >/dev/null || true
    fi
  done <<< "$hosts"
  # Every live host that is not running a job (booting or idle) will take
  # the next queued job, so only busy hosts are unavailable.
  busy=$(gh api "repos/$repo/actions/runners" --paginate \
    -q '[.runners[] | select((.name|startswith("hex-burst-")) and .busy)] | length' 2>/dev/null) || { log "runner list failed"; sleep 60; continue; }
  idle=$(( live - busy ))
  wanted=0
  for run in $(gh api "repos/$repo/actions/runs?status=queued&per_page=100" -q '.workflow_runs[].id' 2>/dev/null); do
    n=$(gh api "repos/$repo/actions/runs/$run/jobs" \
      -q '[.jobs[] | select(.status=="queued" and (.labels|index("hex-burst")))] | length' 2>/dev/null || echo 0)
    (( n == 0 )) && continue
    ok=$(gh api "repos/$repo/actions/runs/$run" -q \
      '(.head_repository.full_name=="'"$repo"'" and .actor.login=="kim-em" and .triggering_actor.login=="kim-em"
        and (.event=="pull_request" or (.event=="push" and .head_branch=="main")))' 2>/dev/null || echo false)
    if [[ "$ok" == true ]]; then
      wanted=$((wanted + n))
    else
      log "cancelling ineligible run $run"; gh api -X POST "repos/$repo/actions/runs/$run/cancel" >/dev/null || true
    fi
  done
  launch=$(( wanted - idle ))
  (( launch > cap - live )) && launch=$(( cap - live ))
  if (( launch > 0 )); then
    log "launching $launch (queued $wanted, idle $idle, live $live)"
    "$here/launch.sh" "$launch" "$itype" || log "launch failed"
  fi
  sleep 60
done
