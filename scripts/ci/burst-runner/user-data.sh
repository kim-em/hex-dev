#!/usr/bin/env bash
# EC2 user data for one temporary burst runner (SPEC/CI.md § Runners).
# launch.sh substitutes __REG_TOKEN__ and __GUARD_B64__. The host has no
# inbound access, no key pair and no instance profile.
set -euxo pipefail
export DEBIAN_FRONTEND=noninteractive
apt-get update
apt-get install -y jq curl git build-essential python3-pip python3-venv unzip zstd
useradd -m -s /bin/bash runner
echo 'runner ALL=(ALL) NOPASSWD:ALL' > /etc/sudoers.d/runner
install -d -o root -g root -m 755 /opt/hex-burst
echo '__GUARD_B64__' | base64 -d > /opt/hex-burst/guard.sh
chown root:root /opt/hex-burst/guard.sh && chmod 755 /opt/hex-burst/guard.sh
iid=$(TOKEN=$(curl -sX PUT http://169.254.169.254/latest/api/token -H 'X-aws-ec2-metadata-token-ttl-seconds: 60'); \
  curl -s -H "X-aws-ec2-metadata-token: $TOKEN" http://169.254.169.254/latest/meta-data/instance-id)
ver=$(curl -s https://api.github.com/repos/actions/runner/releases/latest | jq -r .tag_name | sed 's/^v//')
install -d -o runner -g runner /home/runner/actions-runner
cd /home/runner/actions-runner
curl -sL "https://github.com/actions/runner/releases/download/v${ver}/actions-runner-linux-x64-${ver}.tar.gz" | sudo -u runner tar xz
sudo -u runner ./config.sh --unattended --replace --url https://github.com/kim-em/hex-dev \
  --token '__REG_TOKEN__' --name "hex-burst-${iid}" --labels hex-burst --no-default-labels --work _work
cat >> .env <<'ENV'
ACTIONS_RUNNER_HOOK_JOB_STARTED=/opt/hex-burst/guard.sh
PIP_BREAK_SYSTEM_PACKAGES=1
ENV
./svc.sh install runner
./svc.sh start
