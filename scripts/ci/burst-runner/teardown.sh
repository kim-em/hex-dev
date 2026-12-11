#!/usr/bin/env bash
# Terminate every burst-runner instance and remove its GitHub registration.
set -euo pipefail
tag=hex-burst-runner
ids=$(aws ec2 describe-instances --filters Name=tag:Name,Values=$tag Name=instance-state-name,Values=pending,running,stopping,stopped --query 'Reservations[].Instances[].InstanceId' --output text)
if [[ -n "$ids" ]]; then
  aws ec2 terminate-instances --instance-ids $ids --query 'TerminatingInstances[].InstanceId' --output text
fi
for id in $(gh api repos/kim-em/hex-dev/actions/runners --paginate -q '.runners[] | select(.name | startswith("hex-burst-")) | .id'); do
  gh api -X DELETE "repos/kim-em/hex-dev/actions/runners/$id"
done
