#!/usr/bin/env bash
# Keep TARGET single-job burst runners available while the HEX_BURST_RUNNER
# repository variable is 1, and terminate any instance older than MAX_HOURS.
# Usage: HEX_BURST_ACCOUNT=<id> supervise.sh TARGET [INSTANCE_TYPE] [MAX_HOURS]
set -euo pipefail
target=${1:?target}; itype=${2:-c7i.4xlarge}; max_hours=${3:-6}
here=$(cd "$(dirname "$0")" && pwd)
tag=hex-burst-runner
while true; do
  enabled=$(gh api repos/kim-em/hex-dev/actions/variables/HEX_BURST_RUNNER -q .value 2>/dev/null || echo 0)
  now=$(date +%s)
  aws ec2 describe-instances --filters Name=tag:Name,Values=$tag Name=instance-state-name,Values=pending,running \
    --query 'Reservations[].Instances[].[InstanceId,LaunchTime]' --output text |
  while read -r id launched; do
    [[ -z "$id" ]] && continue
    if (( now - $(date -d "$launched" +%s) > max_hours * 3600 )); then
      echo "expiring $id"; aws ec2 terminate-instances --instance-ids "$id" >/dev/null
    fi
  done
  live=$(aws ec2 describe-instances --filters Name=tag:Name,Values=$tag Name=instance-state-name,Values=pending,running \
    --query 'length(Reservations[].Instances[])' --output text)
  if [[ "$enabled" == 1 ]] && (( live < target )); then
    "$here/launch.sh" $(( target - live )) "$itype"
  fi
  sleep 60
done
