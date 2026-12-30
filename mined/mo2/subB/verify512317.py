# Independent, straightforward check of MO 512317's inequality for an explicit family (exact integers).
#   python verify512317.py "[[], [1], [2], [1,2], [0,1,2]]"
# Steps: take the union-closure of the given sets, check union-closedness, check separation on U = union,
# compute LHS = sum_x 2^{f_x} exactly and compare with RHS = |U| * 2^{|F|/2} by squaring: LHS^2 < |U|^2 * 2^{|F|}.
import sys, ast
from fractions import Fraction

def closure(sets):
    F = set(frozenset(s) for s in sets)
    changed = True
    while changed:
        changed = False
        for A in list(F):
            for B in list(F):
                C = A | B
                if C not in F:
                    F.add(C); changed = True
    return F

def check(sets):
    F0 = set(frozenset(s) for s in sets)
    F = closure(sets)
    U = frozenset().union(*F) if F else frozenset()
    sep = all(any((x in A) != (y in A) for A in F) for x in U for y in U if x != y)
    f = {x: sum(1 for A in F if x in A) for x in U}
    lhs = sum(2 ** fx for fx in f.values())
    lhs2, rhs2 = lhs * lhs, len(U) ** 2 * 2 ** len(F)
    return {
        "given_was_union_closed": F0 == F, "members": len(F), "points": len(U), "separating": sep,
        "frequencies": dict(sorted(f.items())), "LHS": lhs, "LHS^2": lhs2, "RHS^2": rhs2,
        "LHS<RHS": lhs2 < rhs2, "ratio^2": Fraction(lhs2, rhs2), "ratio": (lhs2 / rhs2) ** 0.5,
    }

if __name__ == "__main__":
    fam = ast.literal_eval(sys.argv[1])
    for k, v in check(fam).items():
        print(f"{k}: {v}")
