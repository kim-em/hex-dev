#!/usr/bin/env bash
# Disable routing, terminate every burst-runner instance and remove offline
# hex-burst registrations. Usage: HEX_BURST_ACCOUNT=<id> teardown.sh
set -uo pipefail
tag=hex-burst-runner
status=0
account=$(aws sts get-caller-identity --query Account --output text)
[[ "$account" == "${HEX_BURST_ACCOUNT:?set HEX_BURST_ACCOUNT}" ]] || { echo "wrong AWS account $account" >&2; exit 1; }
gh variable set HEX_BURST_RUNNER --repo kim-em/hex-dev --body 0 || status=1
ids=$(aws ec2 describe-instances --filters Name=tag:Name,Values=$tag Name=instance-state-name,Values=pending,running,stopping,stopped \
  --query 'Reservations[].Instances[].InstanceId' --output text) || status=1
if [[ -n "${ids:-}" ]]; then
  aws ec2 terminate-instances --instance-ids $ids --query 'TerminatingInstances[].InstanceId' --output text || status=1
fi
if runners=$(gh api repos/kim-em/hex-dev/actions/runners --paginate -q '.runners[] | select(.name | startswith("hex-burst-")) | .id'); then
  for id in $runners; do gh api -X DELETE "repos/kim-em/hex-dev/actions/runners/$id" || status=1; done
else
  status=1
fi
exit $status
