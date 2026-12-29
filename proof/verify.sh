#!/bin/sh
# Building the earlier H1 proof from source can be resource intensive.
set -eu
cd "$(dirname "$0")"
if [ ! -d .lake/packages/mathlib ]; then
  lake update
  lake exe cache get
fi
lake build Rosette396
lake env leanchecker -v RosetteExcess
lake env leanchecker -v Rosette396
