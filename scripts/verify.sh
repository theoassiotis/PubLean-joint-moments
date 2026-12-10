#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B verification/check.py
lake build JointMoments +Solution
lake env lean verification/Check.lean
