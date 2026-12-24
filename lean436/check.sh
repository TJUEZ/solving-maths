# 在 186 上并行编译 work/ 里的文件: bash check.sh A B C
cd /data/workspace/wzx/math436/pkgs/formal_conjectures && . ../../env.sh
export LEAN_NUM_THREADS=8
for f in "$@"; do ( s=$(date +%s); nice lake env lean ../../work/$f.lean > ../../work/$f.log 2>&1; echo "== $f exit=$? $(( $(date +%s)-s ))s errors=$(grep -c 'error' ../../work/$f.log)"; grep -A2 "depends on axioms" ../../work/$f.log; grep -n -A6 "error" ../../work/$f.log | head -${ERRL:-30} ) & done; wait
