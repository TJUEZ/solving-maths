# 在 186 上编译依赖 Open Quantum Problem 9 的文件: bash check_ovq9.sh OQP9Hiroshima
# 原题(上游 2026-12-31 新增)用到两个新的 FormalConjecturesForMathlib 文件,186 的快照里没有。
# 私有 overlay work/ovq9 的做法:把 Analysis/Convex/Majorization.lean、Analysis/Matrix/DensityMatrix.lean 原样放到
# ovq9/OvQ9/ 下(改模块路径,否则会遮住快照里的 FormalConjecturesForMathlib 根模块),原题 9.lean 原样放到
# ovq9/FormalConjectures/OpenQuantumProblems/,只多加两行 `public import OvQ9.Majorization` / `OvQ9.DensityMatrix`;
# 再逐个 `lean --root=. -o F.olean -i F.ilean F.lean`。定义和语句与上游逐字相同;另有 GitHub Actions
# (verify-oqp9.yml) 直接对上游 c793c995 的原文件编译核对。
cd /data/workspace/wzx/math436/pkgs/formal_conjectures && . ../../env.sh
export LEAN_NUM_THREADS=8; W=/data/workspace/wzx/math436/work
P=$(lake env printenv LEAN_PATH 2>/dev/null)
for f in "$@"; do ( s=$(date +%s); LEAN_PATH=$W/ovq9:$W/ov:$P timeout 900 nice lean $W/$f.lean > $W/$f.log 2>&1; echo "== $f exit=$? $(( $(date +%s)-s ))s errors=$(grep -c "error" $W/$f.log)"; grep -A2 "depends on axioms" $W/$f.log; grep -v "^$" $W/$f.log | grep -B1 -A14 "error" | head -${ERRL:-80} ) & done; wait
