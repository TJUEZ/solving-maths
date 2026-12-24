#!/bin/bash
# usage: run186.sh X Y ... : copy X.lean ... to 186 and compile them in parallel (Lean 4.33.1)
cd "$(dirname "$0")/.." || exit 1
scp -q $(printf '%s.lean ' "$@") 186:/data/workspace/wzx/math/work/mined_other/
ssh 186 "cd /data/workspace/wzx/math/pkgs/formal_conjectures && . ../../env.sh && for f in $*; do ( nice lake env lean ../../work/mined_other/\$f.lean > /tmp/wzx_\$f.out 2>&1; echo \"exit \$?\" >> /tmp/wzx_\$f.out ) & done; wait; for f in $*; do echo \"===== \$f\"; head -c 7000 /tmp/wzx_\$f.out; done"
