#!/usr/bin/env bash
# Launch N temporary burst runners for kim-em/hex-dev (SPEC/CI.md § Runners).
# Usage: launch.sh COUNT [INSTANCE_TYPE]   (AWS credentials and region from the environment)
set -euo pipefail
count=${1:?count}
itype=${2:-c7i.4xlarge}
here=$(cd "$(dirname "$0")" && pwd)
tag=hex-burst-runner
ami=$(aws ssm get-parameter --name /aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/hvm/ebs-gp3/ami-id --query Parameter.Value --output text)
vpc=$(aws ec2 describe-vpcs --filters Name=is-default,Values=true --query 'Vpcs[0].VpcId' --output text)
sg=$(aws ec2 describe-security-groups --filters Name=group-name,Values=$tag Name=vpc-id,Values="$vpc" --query 'SecurityGroups[0].GroupId' --output text)
if [[ "$sg" == None ]]; then
  # No inbound rules: the runner only makes outbound HTTPS connections.
  sg=$(aws ec2 create-security-group --group-name $tag --vpc-id "$vpc" \
    --description "hex-dev burst runners: no inbound" --query GroupId --output text)
fi
guard_b64=$(base64 -w0 "$here/guard.sh")
for _ in $(seq "$count"); do
  token=$(gh api -X POST repos/kim-em/hex-dev/actions/runners/registration-token -q .token)
  ud=$(sed -e "s|__REG_TOKEN__|$token|" -e "s|__GUARD_B64__|$guard_b64|" "$here/user-data.sh")
  aws ec2 run-instances --image-id "$ami" --instance-type "$itype" --count 1 \
    --security-group-ids "$sg" \
    --metadata-options HttpTokens=required,HttpPutResponseHopLimit=1 \
    --block-device-mappings 'DeviceName=/dev/sda1,Ebs={VolumeSize=200,VolumeType=gp3,DeleteOnTermination=true}' \
    --instance-initiated-shutdown-behavior terminate \
    --tag-specifications "ResourceType=instance,Tags=[{Key=Name,Value=$tag},{Key=Purpose,Value=temporary GitHub Actions runner for kim-em/hex-dev}]" \
    --user-data "$ud" --query 'Instances[0].InstanceId' --output text
done
