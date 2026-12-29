#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -n "${LEAN_PATH:-}" ]; then
  lean -j4 -o RosetteAffine.olean RosetteAffine.lean > new-check.log
  LEAN_PATH="$PWD:$LEAN_PATH" "$(lean --print-prefix)/bin/leanchecker" -v RosetteAffine
else
  lake update
  lake exe cache get
  lake build RosetteAffine > new-check.log
  lake env leanchecker -v RosetteAffine
fi
cat new-check.log
if grep -E 'sorryAx|uses .sorry.|error:' new-check.log; then exit 1; fi
grep -F 'RosetteSieve.almost_affine' new-check.log >/dev/null
python3 tests.py > new-tests.log
diff -u checks/tests.log new-tests.log
