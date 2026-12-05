#!/usr/bin/env bash
# Independently build and compare the theorem exports from a pinned project.
set -euo pipefail

if (( $# != 1 )); then
  printf 'Usage: %s NEW_EVIDENCE_DIRECTORY\n' "$0" >&2
  exit 2
fi

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
output=$(realpath -m -- "$1")
mkdir -- "$output"
mkdir "$output/challenge"
cd "$root"
unset LEAN_PATH LEAN_SRC_PATH
export LAKE_ARTIFACT_CACHE=false LEAN_NUM_THREADS=2 LEAN_ABORT_ON_PANIC=1
toolchain=$(lean --print-prefix)
export PATH="$toolchain/bin:$PATH"
bwrap=$(realpath -- "$(command -v "${COMPARATOR_BWRAP:-bwrap}")")
export COMPARATOR_BWRAP="$bwrap"

test "$(lean --version)" = \
  'Lean (version 4.35.0-rc4, x86_64-unknown-linux-gnu, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364, Release)'
nanoda_help=$(nanoda_bin --help)
test "$(head -1 <<< "$nanoda_help")" = 'nanoda_bin 0.4.19'
{
  lean --version
  lake --version
  head -1 <<< "$nanoda_help"
  "$bwrap" --version
  sha256sum "$toolchain/bin/"{lean,lake,leanexport,leanchecker,nanoda_bin} "$bwrap"
  sha256sum "$toolchain/src/lean/lake/Lake/CLI/"{Main,Check}.lean \
    "$toolchain/src/lean/lake/Lake/Check/Compare.lean"
} > "$output/tools.txt"

target=LSE.repeated_prime_supports
cp comparator.json "$output/comparator.json"
jq -e --arg theorem "$target" '
  keys == ["challenge_module","definition_names","enable_nanoda","permitted_axioms","solution_module","theorem_names"]
  and .challenge_module == "Challenge"
  and .solution_module == "Solution"
  and .theorem_names == [$theorem]
  and .definition_names == []
  and .enable_nanoda == true
  and (.permitted_axioms | sort) == ["Classical.choice","Quot.sound","propext"]
' "$output/comparator.json" > /dev/null

# Exact builtin and primitive targets from Lean 4.35.0-rc4 Lake.Check.compareIt.
targets=(Quot Quot.mk Quot.lift Quot.ind "$target" propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam)
printf '%s\n' "${targets[@]}" > "$output/export-targets.txt"
test -f .lake/build/lib/lean/LSE.olean
test ! -e .lake/build/lib/lean/Challenge.olean
solution_path=$(lake env printenv LEAN_PATH)
project_objects="$root/.lake/build/lib/lean"
upstream_path=$(tr ':' '\n' <<< "$solution_path" | awk -v root="$project_objects" '$0 != root && $0 != ""' | paste -sd:)
test -n "$upstream_path"
case ":$upstream_path:" in
  *":$project_objects:"*|*":.lake/build/lib/lean:"*) exit 2 ;;
esac
printf '%s\n' "$upstream_path" > "$output/upstream-path.txt"
sha256sum LSE.lean LSE/Statement.lean Challenge.lean Solution.lean \
  lean-toolchain lake-manifest.json comparator.json verification/palomar.sh > "$output/source-inputs.sha256"

cp Challenge.lean "$output/challenge/Challenge.lean"
(
  cd "$output/challenge"
  test "$(sed -nE '/^(public |meta )?import /p' Challenge.lean)" = 'public import Mathlib'
  LEAN_PATH="$upstream_path" lean -j 2 -o Challenge.olean Challenge.lean \
    > "$output/challenge-build.log" 2>&1
  test "$(grep -c 'warning:' "$output/challenge-build.log")" -eq 1
  grep -Ex '^Challenge\.lean:[0-9]+:[0-9]+: warning: declaration uses .sorry.$' \
    "$output/challenge-build.log"
  LEAN_PATH="$PWD:$upstream_path" leanexport Challenge -- "${targets[@]}" \
    > "$output/Challenge.ndjson" 2> "$output/challenge-export.stderr"
)
cmp Challenge.lean "$output/challenge/Challenge.lean"

LEAN_PATH="$solution_path" lean -j 2 -DwarningAsError=true \
  -o "$project_objects/Solution.olean" Solution.lean > "$output/solution-build.log" 2>&1
LEAN_PATH="$solution_path" lean -j 2 -DwarningAsError=true SolutionAxioms.lean \
  > "$output/solution-axioms.log" 2>&1
grep -Fx "'$target' depends on axioms: [propext, Classical.choice, Quot.sound]" "$output/solution-axioms.log"
LEAN_PATH="$solution_path" leanexport Solution -- "${targets[@]}" \
  > "$output/Solution.ndjson" 2> "$output/solution-export.stderr"
test ! -s "$output/challenge-export.stderr"
test ! -s "$output/solution-export.stderr"
sha256sum --check --strict "$output/source-inputs.sha256"

cd "$output"
jq -n --arg path "$output/Solution.ndjson" '
  {use_stdin: false, export_file_path: $path,
   permitted_axioms: ["propext","Quot.sound","Classical.choice"],
   unpermitted_axiom_hard_error: true, unsafe_permit_all_axioms: false,
   num_threads: 4, nat_extension: true, string_extension: true, print_success_message: true}
' > nanoda-strict.json
sha256sum Challenge.ndjson Solution.ndjson > exports.sha256
sha256sum comparator.json nanoda-strict.json > configs.sha256
wc -c Challenge.ndjson Solution.ndjson > export-bytes.txt
date -u +%FT%TZ > kernels-start.txt
time_run() {
  local report=$1 stdout=$2 stderr=$3
  shift 3
  if [[ -x /usr/bin/time ]]; then
    /usr/bin/time -v -o "$report" "$@" > "$stdout" 2> "$stderr"
  else
    { time "$@" > "$stdout" 2> "$stderr"; } 2> "$report"
  fi
}
set +e
time_run comparator.resources comparator.stdout comparator.stderr lake comparator --config "$output/comparator.json" \
  --challenge-from-export "$output/Challenge.ndjson" --solution-from-export "$output/Solution.ndjson"
comparator_exit=$?
printf '%s\n' "$comparator_exit" > comparator.exit
time_run nanoda.resources nanoda.stdout nanoda.stderr "$bwrap" \
  --ro-bind / / --dev /dev --proc /proc --unshare-all --die-with-parent \
  --tmpfs /home --tmpfs /root --tmpfs /run/user --tmpfs /tmp \
  --ro-bind "$output" "$output" --ro-bind "$toolchain" "$toolchain" --chdir "$output" \
  --clearenv -- "$toolchain/bin/nanoda_bin" "$output/nanoda-strict.json"
nanoda_exit=$?
printf '%s\n' "$nanoda_exit" > nanoda.exit
set -e
date -u +%FT%TZ > kernels-end.txt
test "$comparator_exit" -eq 0
test "$nanoda_exit" -eq 0
grep -Fx 'Your solution is okay!' comparator.stdout
grep -Fx 'nanoda kernel accepts the solution' comparator.stdout
grep -Fx 'Lean default kernel accepts the solution' comparator.stdout
test ! -s comparator.stderr
test ! -s nanoda.stderr
sha256sum --check --strict exports.sha256 configs.sha256
printf 'LSE_PALOMAR_PASS\n'
