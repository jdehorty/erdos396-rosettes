#!/bin/sh
set -eu
cd "$(dirname "$0")"
shasum -a 256 -c SHA256SUMS
mkdir -p new-checks
python3 tests.py > new-checks/tests.log
diff -u verify/checked.log new-checks/tests.log
if [ -z "${LEAN_PATH:-}" ]; then
  lake update
  lake exe cache get
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
fi
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in ShiftOne GapStrip Adjacent; do
  lean -j4 -o "$m.olean" "$m.lean" > "new-checks/$m.log" 2>&1 || { cat "new-checks/$m.log"; exit 1; }
  if grep -E 'sorryAx|uses .sorry.|error:' "new-checks/$m.log"; then exit 1; fi
  "$(lean --print-prefix)/bin/leanchecker" -v "$m"
done
