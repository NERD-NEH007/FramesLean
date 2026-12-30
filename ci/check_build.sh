#!/bin/bash
# FramesLean: check a clean `lake build` log.
#   COVERAGE: every module in MODULES has a "Built <m>" line;
#   ERRORS:   no "error:" line;
#   SORRY:    "declaration uses `sorry`" only in the pinned statements, with exactly the expected count in each
#             (Frames36/Statement.lean 6, FramesTau/Statement.lean 2, BalanceLaw/Statement.lean 6, TieCount/RankTwoStatement.lean 2, TieCount/Statement.lean 6, BalanceRankThree/Statement.lean 11,
#             SpinorValue/Statement.lean 12, CenteredCodimTwo/Statement.lean 12, StripErasure/Statement.lean 13, RealFlagThree/Statement.lean 9, TwoRowOrder/Statement.lean 13, FriedmanSaddle/Statement.lean 13, FlagThree/Statement.lean 9, CenteredTwoRow/Statement.lean 12, SimplexRecursion/Statement.lean 14, FrameDeletion/Statement.lean 8, DeficitIdentity/Statement.lean 9, RelationAMGM/Statement.lean 6) and in no other file;
#   WARNINGS: the build has known linter warnings (unused tactics and simp arguments, unused variables, one
#             deprecation). Their exact counts per (file, message) are pinned in ci/warning_baseline.tsv; the
#             warnings of this log (ci/warnings_of.sh) must equal that baseline exactly. Any new or extra warning fails.
#   bash ci/check_build.sh BUILD_LOG MODULES
set -euo pipefail
BUILD=$1; MODS=$2
D=$(cd "$(dirname "$0")" && pwd)
missing=0
for m in $(cat "$MODS"); do
  grep -qE "Built $m( |$)" "$BUILD" || { echo "COVERAGE FAIL: no 'Built $m' line"; missing=1; }
done
[ "$missing" = 0 ] || exit 1
echo "COVERAGE OK: $(wc -l < "$MODS") modules built in this run"
if grep -qE "(^|[^a-z])error:" "$BUILD"; then echo "ERROR LINES FOUND"; grep -E "(^|[^a-z])error:" "$BUILD" | head; exit 1; fi
bad=0
for spec in Frames36/Statement.lean:6 FramesTau/Statement.lean:2 BalanceLaw/Statement.lean:6 TieCount/RankTwoStatement.lean:2 TieCount/Statement.lean:6 BalanceRankThree/Statement.lean:11 SpinorValue/Statement.lean:12 CenteredCodimTwo/Statement.lean:12 StripErasure/Statement.lean:13 RealFlagThree/Statement.lean:9 TwoRowOrder/Statement.lean:13 FriedmanSaddle/Statement.lean:13 FlagThree/Statement.lean:9 CenteredTwoRow/Statement.lean:12 SimplexRecursion/Statement.lean:14 FrameDeletion/Statement.lean:8 DeficitIdentity/Statement.lean:9 RelationAMGM/Statement.lean:6; do
  f=${spec%:*}; want=${spec##*:}
  got=$(grep 'declaration uses `sorry`' "$BUILD" | grep -c "warning: $f:" || true)
  echo "sorry warnings in $f: $got (expected $want)"
  [ "$got" = "$want" ] || bad=1
done
total=$(grep -c 'declaration uses `sorry`' "$BUILD" || true)
echo "sorry warnings in total: $total (expected 163)"
[ "$total" = 163 ] || bad=1
[ "$bad" = 0 ] || { echo "SORRY CHECK FAIL"; exit 1; }
echo "SORRY CHECK OK"
if ! diff <(grep -v '^#' "$D/warning_baseline.tsv") <(bash "$D/warnings_of.sh" "$BUILD"); then
  echo "WARNING CHECK FAIL: the warnings differ from ci/warning_baseline.tsv (lines '<' baseline, '>' this build)"
  exit 1
fi
n=$(grep -v '^#' "$D/warning_baseline.tsv" | awk -F'\t' '{s += $1} END {print s}')
k=$(grep -vc '^#' "$D/warning_baseline.tsv")
echo "warning lines: $n in $k distinct (file, message) keys, exactly the pinned baseline"
echo "WARNING CHECK OK"
echo "CHECK OK"
