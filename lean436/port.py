"""把 4.33 环境下的证明改写成直接 import 上游原题的版本,由 Lean 核对语句一致。
用法: python lean436/port.py   (输出到 lean436/*.lean)"""
import re, pathlib
R = pathlib.Path(__file__).resolve().parent.parent
O = R / "lean436"
W = "WrittenOnTheWallII.GraphConjecture"
J = [ # 源文件, 上游模块, 命名空间, 定理, 需删除的抄录定义
 ("mined/erdos/Erdos1039RootsOfUnity","ErdosProblems.«1039»","Erdos1039","erdos_1039.variants.roots_of_unity",["ρ"]),
 ("mined/other/WOWII28","WrittenOnTheWallII.GraphConjecture28",W+"28","conjecture28",[]),
 ("mined/other/WOWII128","WrittenOnTheWallII.GraphConjecture128",W+"128","conjecture128",[]),
 ("mined/other/WOWII326","WrittenOnTheWallII.GraphConjecture326",W+"326","conjecture326",[]),
 ("mined/other/SSW2","Other.SandsSauerWoodrow","SandsSauerWoodrow","sands_sauer_woodrow.variants.two_colours",["MonoReachable"]),
 ("mined/other/SSW3","Other.SandsSauerWoodrow","SandsSauerWoodrow","sands_sauer_woodrow.variants.two_colours_at_each_vertex",["MonoReachable","HasRainbowTriangle"]),
 ("mined/other/SAWLimit","Wikipedia.SelfAvoidingWalk","SelfAvoidingWalk","tendsto_connectiveConstant_integerLattice",["integerLattice","numSAWFrom","cN","connectiveConstant"]),
]
for src, mod, ns, thm, defs in J:
    s = (R/(src+".lean")).read_text(encoding="utf-8")
    s, k = re.subn(r"^import FormalConjecturesUtil$", "import FormalConjecturesUtil\nimport FormalConjectures."+mod, s, flags=re.M)
    assert k == 1
    for d in defs:
        # 可选 docstring + def,直到下一个空行
        s, k = re.subn(r"(?:^/--(?:(?!-/).)*?-/\n)?^(?:noncomputable )?def "+re.escape(d)+r"\b.*?\n(?=\n)", "", s, flags=re.M|re.S)
        assert k == 1, (src, d, k)
    s = re.sub(r"(?:^/--(?:(?!-/).)*?-/\n)?^example : .*?\n(?=\n)", "", s, flags=re.M|re.S)
    s = re.sub(r"^#print axioms .*$", "", s, flags=re.M)
    s, k = re.subn(r"^theorem "+re.escape(thm)+r"(?=[\s:])", "theorem "+thm+".proof", s, flags=re.M)
    assert k == 1, (src, k)
    f = f"{ns}.{thm}"
    s = s.rstrip()+f"\n\n/-- 与上游原题语句完全一致(由 Lean 核对)。 -/\nexample : type_of% @{f} := @{f}.proof\n\n#print axioms {f}.proof\n"
    (O/(pathlib.Path(src).name+".lean")).write_text(s, encoding="utf-8", newline="\n")
