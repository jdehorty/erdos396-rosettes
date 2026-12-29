#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -n "${LEAN_PATH:-}" ]; then
  lean -j2 -o JointAudit.olean JointAudit.lean > checks/build.log 2>&1
  LEAN_PATH="$PWD:$LEAN_PATH" "$(lean --print-prefix)/bin/leanchecker" -v JointAudit > checks/kernel.log 2>&1
else
  lake update
  lake exe cache get
  lake build JointAudit > checks/build.log 2>&1
  lake env leanchecker -v JointAudit > checks/kernel.log 2>&1
fi
grep -F 'Joint.strip_joint' checks/build.log >/dev/null
if grep -E 'sorryAx|declaration uses .sorry.|error:' checks/build.log; then exit 1; fi
echo REPLAY_OK >> checks/kernel.log
