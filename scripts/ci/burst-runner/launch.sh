#!/usr/bin/env bash
# Launch COUNT single-job burst runners for kim-em/hex-dev (SPEC/CI.md § Runners).
# Usage: HEX_BURST_ACCOUNT=<aws account id> launch.sh COUNT [INSTANCE_TYPE]
set -euo pipefail
count=${1:?count}
itype=${2:-c7i.4xlarge}
here=$(cd "$(dirname "$0")" && pwd)
tag=hex-burst-runner
account=$(aws sts get-caller-identity --query Account --output text)
[[ "$account" == "${HEX_BURST_ACCOUNT:?set HEX_BURST_ACCOUNT}" ]] || { echo "wrong AWS account $account" >&2; exit 1; }
ami=$(aws ssm get-parameter --name /aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/hvm/ebs-gp3/ami-id --query Parameter.Value --output text)
vpc=$(aws ec2 describe-vpcs --filters Name=is-default,Values=true --query 'Vpcs[0].VpcId' --output text)
sg=$(aws ec2 describe-security-groups --filters Name=group-name,Values=$tag Name=vpc-id,Values="$vpc" --query 'SecurityGroups[0].GroupId' --output text)
if [[ "$sg" == None ]]; then
  sg=$(aws ec2 create-security-group --group-name $tag --vpc-id "$vpc" \
    --description "hex-dev burst runners: no inbound" --query GroupId --output text)
fi
ingress=$(aws ec2 describe-security-groups --group-ids "$sg" --query 'length(SecurityGroups[0].IpPermissions)' --output text)
[[ "$ingress" == 0 ]] || { echo "security group $sg has inbound rules" >&2; exit 1; }
guard_b64=$(base64 -w0 "$here/guard.sh")
for _ in $(seq "$count"); do
  name="hex-burst-$(date +%s)-$RANDOM"
  # Single-use configuration: one runner, one job, no reusable token.
  jit=$(gh api -X POST repos/kim-em/hex-dev/actions/runners/generate-jitconfig \
    -f name="$name" -F runner_group_id=1 -f 'labels[]=hex-burst' -f work_folder=_work -q .encoded_jit_config)
  ud=$(mktemp); trap 'rm -f "$ud"' EXIT
  sed -e "s|__JIT_CONFIG__|$jit|" -e "s|__GUARD_B64__|$guard_b64|" "$here/user-data.sh" > "$ud"
  aws ec2 run-instances --image-id "$ami" --instance-type "$itype" --count 1 \
    --security-group-ids "$sg" \
    --metadata-options HttpTokens=required,HttpPutResponseHopLimit=1 \
    --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=200,VolumeType=gp3,DeleteOnTermination=true}' \
    --instance-initiated-shutdown-behavior terminate \
    --tag-specifications "ResourceType=instance,Tags=[{Key=Name,Value=$tag},{Key=Runner,Value=$name}]" \
    --user-data "file://$ud" --query 'Instances[0].InstanceId' --output text
  rm -f "$ud"
done
