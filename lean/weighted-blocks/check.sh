#!/usr/bin/env bash
# Run from the project root as described in VERIFY.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d "${TMPDIR:-/tmp}/weighted-corner.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
check() {
  local src="$1" name="$2" log="$out/$2.log"
  printf '\nChecking %s\n' "$name"
  if ! lean -R "$src" -o "$out/$name.olean" "$src/$name.lean" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  cat "$log"
  if grep -Eq '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$src/$name.lean"; then
    echo "Review unchecked constructs in $name.lean" >&2
    exit 1
  fi
  if ! grep -Eq '(depends on axioms:|does not depend on any axioms)' "$log" ||
     grep -Eq '(warning:|error:|sorryAx)' "$log" ||
     grep 'depends on axioms:' "$log" | grep -Ev 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "Review diagnostics or axiom list in $name.lean" >&2
    exit 1
  fi
}
check "$here/.." TangentKernel
for name in WBase WClosed WShort WWedge WLinear WRows WSpace WBound WSecant WGrid WReduce WCore WSparse WHit WSeven WTable WSix WChange WUpper WResult WAlgebra WTransport WNormalize WPointed WLimit WCyclic WInvertible WLine WSmall WColumn WLow WBini WFlag WDefect WRestrict WActive WSingular WPivot WThree WCut WExact WCosts WLocate
do
  check "$here" "$name"
done
for file in "$here"/*.lean; do
  [ -f "$out/$(basename "$file" .lean).olean" ] || { echo "Module omitted from check $file" >&2; exit 1; }
done
