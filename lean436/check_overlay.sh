# 在 186 上编译 work/ 里的文件,优先使用 work/ov 中的新版上游原题(快照里没有或已过时的): bash check_overlay.sh A B
# 先把新版原题编译进 ov: cd work/ov && lean --root=. -o F.olean -i F.ilean F.lean (F 是 FormalConjectures/... 路径)
cd /data/workspace/wzx/math436/pkgs/formal_conjectures && . ../../env.sh
export LEAN_NUM_THREADS=8; W=/data/workspace/wzx/math436/work
P=$(lake env printenv LEAN_PATH)
for f in "$@"; do ( s=$(date +%s); LEAN_PATH=$W/ov:$P timeout 300 nice lean $W/$f.lean > $W/$f.log 2>&1; echo "== $f exit=$? $(( $(date +%s)-s ))s errors=$(grep -c "error" $W/$f.log)"; grep -A2 "depends on axioms" $W/$f.log; grep -v "linter\|^$" $W/$f.log | grep -A14 "error" | head -${ERRL:-60} ) & done; wait
