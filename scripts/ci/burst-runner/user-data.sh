#!/usr/bin/env bash
# EC2 user data for one single-job burst runner (SPEC/CI.md § Runners).
# launch.sh substitutes __JIT_CONFIG__ (a single-use, one-job runner
# configuration) and __GUARD_B64__. The instance has no inbound access, no
# key pair and no instance profile, and terminates when its one job ends.
set -euo pipefail
trap 'shutdown -h now' EXIT
export DEBIAN_FRONTEND=noninteractive
runner_version=2.339.0
runner_sha256=f0838d46be1acab720e7d01fdb60ff7b3b5b6c763c3de9d045aadfcbbb4a1599
apt-get update
apt-get install -y jq curl git build-essential python3-pip python3-venv unzip zstd
useradd -m -s /bin/bash runner
echo 'runner ALL=(ALL) NOPASSWD:ALL' > /etc/sudoers.d/runner
install -d -o root -g root -m 755 /opt/hex-burst
echo '__GUARD_B64__' | base64 -d > /opt/hex-burst/guard.sh
chmod 755 /opt/hex-burst/guard.sh
install -d -o runner -g runner /home/runner/actions-runner
cd /home/runner/actions-runner
curl -fsSL --retry 5 -o runner.tgz \
  "https://github.com/actions/runner/releases/download/v${runner_version}/actions-runner-linux-x64-${runner_version}.tar.gz"
echo "${runner_sha256}  runner.tgz" | sha256sum -c -
sudo -u runner tar xzf runner.tgz && rm runner.tgz
./bin/installdependencies.sh
printf '%s\n' 'ACTIONS_RUNNER_HOOK_JOB_STARTED=/opt/hex-burst/guard.sh' 'PIP_BREAK_SYSTEM_PACKAGES=1' > .env
chown runner:runner .env
# Runs exactly one job, then exits; the EXIT trap then terminates the host.
sudo -u runner ./run.sh --jitconfig '__JIT_CONFIG__'
