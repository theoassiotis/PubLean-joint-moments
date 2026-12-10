#!/usr/bin/env bash
# Run from a dedicated checkout with pinned dependencies available to Lake.
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
cd "$repo"

usage() {
  echo "Usage: comparators/verify.sh {--native|--docker-export IMAGE} OUTPUT_DIRECTORY" >&2
  exit 2
}

case "${1:-}" in
  --native) [[ $# == 2 ]] || usage; mode=$1; output=$2 ;;
  --docker-export) [[ $# == 3 ]] || usage; mode=$1; image=$2; output=$3 ;;
  *) usage ;;
esac
mkdir -- "$output"
output=$(realpath "$output")
config_dir="$repo/comparators"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

run() {
  local name=$1 status=0
  shift
  printf 'Running %s\n' "$name"
  "$@" > "$output/$name.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$name" "$status" | tee -a "$output/status.tsv"
  return "$status"
}

# The metadata check also prevents choosing an accidentally active elan toolchain.
toolchain=$(realpath "$(lean --print-prefix)")
lean --version | tee "$output/toolchain.txt"
grep -q 'version 4\.35\.0,.*commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$output/toolchain.txt"
sha256sum verification/source.json > "$output/source-record.sha256"
sha256sum lean-toolchain lakefile.toml lake-manifest.json \
  comparators/ComparatorObjects.lean comparators/Challenge.lean comparators/Solution.lean \
  comparators/comparator.json comparators/comparator-independent.json comparators/verify.sh \
  > "$output/inputs.sha256"

# Refuse shared package or build directories before Lake can write to them.
for directory in .lake .lake/build .lake/packages; do
  [[ ! -L $directory ]] || { echo "Use project-owned build directories" >&2; exit 2; }
done
python3 -B verification/check.py

run ordinary-build lake --no-cache --fail-fast build JointMoments
python3 - "$repo" <<'PY' > "$output/dependencies.tsv"
from pathlib import Path
import json
import subprocess
import sys

root = Path(sys.argv[1])
manifest = json.loads((root / 'lake-manifest.json').read_text())
packages = root / manifest['packagesDir']
for p in manifest['packages']:
    name = p['name'].strip('«»')
    if p['type'] == 'path':
        package = (root / p['dir']).resolve()
        if not package.is_relative_to(root / 'vendor'):
            raise SystemExit(f'{name}: local companion outside vendor')
        print(name, 'bundled', sep='\t')
        continue
    package = packages / name
    head = subprocess.check_output(['git', '-C', str(package), 'rev-parse', 'HEAD'], text=True).strip()
    if head != p['rev']:
        raise SystemExit(f'{name}: revision mismatch')
    print(name, head, sep='\t')
PY

if [[ $mode == --native ]]; then
  run comparator lake comparator --config comparators/comparator.json
  run comparator-independent lake comparator --config comparators/comparator-independent.json
  exit
fi

# Use Lake's documented supplied-export mode. Compile and export each input
# independently in a container with no network and read-only inputs. The
# judge has access only to those exports, configs, and the pinned toolchain.
docker image inspect --format '{{.Id}}' "$image" > "$output/container-image.txt"
run comparator-objects lake --no-cache --fail-fast build +ComparatorObjects

# Use Lake's actual path, including the nested Orbital Beta compatibility
# library. Resolve each entry before translating it to container paths.
container_lean_path=$(lake env printenv LEAN_PATH | python3 -c '
import sys
from pathlib import Path
repo, toolchain = map(Path, sys.argv[1:])
paths = []
for entry in sys.stdin.read().strip().split(":"):
    entry = Path(entry).resolve()
    if entry.is_relative_to(repo):
        paths.append(str(Path("/project") / entry.relative_to(repo)))
    elif entry.is_relative_to(toolchain):
        paths.append(str(Path("/opt/lean") / entry.relative_to(toolchain)))
    else:
        raise SystemExit(f"Unexpected Lean search path outside the isolated checkout: {entry}")
print(":".join(paths))
' "$repo" "$toolchain")


# The export target list mirrors Lake 4.35.0's Check.lean primitiveTargets
# and builtinTargets (with Quot.sound permitted). The checks compare the body
# of every definition reachable from each named statement.
mapfile -t names < <(python3 - "$config_dir/comparator.json" <<'PY'
import json
import sys
p = json.load(open(sys.argv[1]))
assert not p['definition_names']
assert p['permitted_axioms'] == ['propext', 'Classical.choice', 'Quot.sound']
print('\n'.join(p['theorem_names'] + p['permitted_axioms']))
PY
)
[[ ${#names[@]} -gt 3 ]]
targets=(Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam "${names[@]}")

run_container() {
  # These user IDs give the process read access to the owner's private files
  # on the host. For other Docker UID mappings set COMPARATOR_CONTAINER_USER.
  docker run --rm --network none --read-only --cap-drop ALL \
    --security-opt no-new-privileges --pids-limit 256 \
    --user "${COMPARATOR_CONTAINER_USER:-$(id -u):$(id -g)}" \
    --tmpfs /tmp:rw,nosuid,nodev,noexec,size=64m \
    --mount "type=bind,src=$toolchain,dst=/opt/lean,readonly" \
    -e PATH=/opt/lean/bin:/usr/bin:/bin -e HOME=/tmp \
    -e "LEAN_NUM_THREADS=$LEAN_NUM_THREADS" "$@"
}

export_module() {
  local mod=$1 out="$output/$1"
  mkdir -- "$out"
  run_container --mount "type=bind,src=$repo,dst=/project,readonly" \
    --mount "type=bind,src=$out,dst=/out" \
    -e "LEAN_PATH=/out:$container_lean_path" \
    --workdir /project/comparators "$image" /bin/bash -euc '
      mod=$1
      shift
      lean -DautoImplicit=false -o "/out/$mod.olean" "$mod.lean"
      leanexport "$mod" -- "$@" > /out/export.ndjson
    ' bash "$mod" "${targets[@]}"
}

judge() {
  local config=$1
  run_container \
    --mount "type=bind,src=$config_dir/$config,dst=/config.json,readonly" \
    --mount "type=bind,src=$output/Challenge/export.ndjson,dst=/challenge.ndjson,readonly" \
    --mount "type=bind,src=$output/Solution/export.ndjson,dst=/solution.ndjson,readonly" \
    --workdir /tmp "$image" \
    lake comparator --config /config.json --challenge-from-export /challenge.ndjson \
      --solution-from-export /solution.ndjson --inadvisably-no-sandbox
}

run export-challenge export_module Challenge
run export-solution export_module Solution
(cd "$output"; sha256sum Challenge/export.ndjson Solution/export.ndjson) > "$output/exports.sha256"
run comparator judge comparator.json
run comparator-independent judge comparator-independent.json
