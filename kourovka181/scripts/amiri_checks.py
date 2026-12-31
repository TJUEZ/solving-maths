# amiri_checks.py -- computational checks of the statements in Amiri, arXiv:2002.11455v18, Section 2,
# and of the Hall condition for Kourovka 18.1 itself.
import sys, time, itertools
from collections import Counter
import numpy as np
import networkx as nx
sys.path.insert(0, '.')
from fglib import *
from groups_list import build


# ------------------------------------------------------------------ flows
def hall_ok(gcounts, ccounts):
    """Is there an injection from the G-multiset (order -> count) into the target multiset
    with o(x) | o(f(x))?"""
    D = nx.DiGraph()
    tot = 0
    for e, c in gcounts.items():
        if c:
            D.add_edge('s', ('g', e), capacity=c)
            tot += c
    for f, c in ccounts.items():
        if c:
            D.add_edge(('c', f), 't', capacity=c)
    for e, c in gcounts.items():
        if not c:
            continue
        for f, c2 in ccounts.items():
            if c2 and f % e == 0:
                D.add_edge(('g', e), ('c', f), capacity=c)
    if tot == 0:
        return True
    if 't' not in D:
        return False
    return nx.maximum_flow_value(D, 's', 't') == tot


def cyclic_counts(n):
    return {f: phi(f) for f in divisors(n)}


# ------------------------------------------------------------------ group helpers
class Info:
    def __init__(self, G):
        self.G = G
        self.n = G.n
        self.o = [int(x) for x in G.orders]
        self.classes = G.conj_classes()
        self.class_of = G.class_of
        self.exp = G.exponent()
        self.primes = sorted(factorize(self.n))
        self._pp = {}

    def pi_part(self, x, primes):
        """index of the pi-part of element x (pi = set of primes)."""
        key = (x, tuple(primes))
        if key in self._pp:
            return self._pp[key]
        o = self.o[x]
        opi = 1
        for p in primes:
            opi *= ppart(o, p)
        oc = o // opi
        # k = 1 mod opi, 0 mod oc
        if opi == 1:
            k = 0
        elif oc == 1:
            k = 1
        else:
            k = oc * pow(oc, -1, opi)
        r = self.G.power(x, k % o if o > 1 else 0)
        self._pp[key] = r
        return r

    def gen_class_set(self, a):
        """[a]^G : all generators of all conjugates of <a> (as a set of indices)."""
        t = self.o[a]
        S = set()
        for i in range(1, t + 1):
            if gcd(i, t) == 1:
                ai = self.G.power(a, i)
                S.update(int(y) for y in self.classes[self.class_of[ai]])
        return S


def sol_struct(I, Bset, primes_t, d):
    """{x : x_pi in Bset and x_{pi'}^d = 1}, pi = primes_t (Bset consists of pi-elements)."""
    res = []
    for x in range(I.n):
        xp = I.pi_part(x, primes_t)
        if xp in Bset:
            o = I.o[x]
            orest = o // I.o[xp]
            if d % orest == 0:
                res.append(x)
    return res


def sol_literal(I, Bset, d):
    """Amiri's literal definition: {x : x^m in B^G for some divisor m of d} (Bset conj-closed)."""
    res = []
    ms = divisors(d)
    for x in range(I.n):
        for m in ms:
            if I.G.power(x, m) in Bset:
                res.append(x)
                break
    return res


# ------------------------------------------------------------------ Prop dis (v)
def check_prop_dis_v(I, log):
    n = I.n
    bad = 0
    tested = 0
    reps = [int(c[0]) for c in I.classes]
    done_cyc = set()
    for a in reps:
        t = I.o[a]
        key = frozenset(I.gen_class_set(a))
        if key in done_cyc:
            continue
        done_cyc.add(key)
        Bset = set(key)
        pt = sorted(factorize(t)) if t > 1 else []
        for d in divisors(n):
            if gcd(d, t) != 1:
                continue
            S = sol_struct(I, Bset, pt, d)
            tested += 1
            L = sol_literal(I, Bset, d)
            if sorted(S) != sorted(L):
                log('  !! literal/structural Sol mismatch a-order %d d=%d' % (t, d))
            if len(S) % lcm(phi(t), d) != 0:
                bad += 1
                log('  !! Prop dis(v) FAILS: o(a)=%d d=%d |Sol|=%d' % (t, d, len(S)))
    return tested, bad


# ------------------------------------------------------------------ Theorem main3341
def coset_types(n, p, alpha, d):
    """usable cosets of C_d in C_n (elements with p^alpha | order), grouped by type T (subset of primes of d)."""
    fd = factorize(d)
    qs = sorted(fd)
    fn = factorize(n)
    base = ppart(n, p) - p ** (alpha - 1)
    for r, a in fn.items():
        if r != p and r not in fd:
            base *= r ** a
    types = []
    for k in range(len(qs) + 1):
        for T in itertools.combinations(qs, k):
            N = base
            for q in T:
                N *= (ppart(n, q) // ppart(d, q) - 1)
            if N > 0:
                dT = 1
                for q in T:
                    dT *= ppart(d, q)
                dTc = d // dT
                prof = Counter()
                for w in divisors(dTc):
                    prof[p ** alpha * dT * w] += phi(w) * dT
                types.append((frozenset(T), N, prof))
    return types


def main3341_feasible(I, Sset, p, alpha, d):
    """Does there exist a union of |S|/d usable C_d-cosets admitting an order-divisibility bijection from S?"""
    n = I.n
    if len(Sset) % d != 0:
        return False, 'size not divisible by d'
    K = len(Sset) // d
    g = Counter(I.o[x] for x in Sset)
    types = coset_types(n, p, alpha, d)
    types.sort(key=lambda t: -len(t[0]))
    # enumerate non-dominated choices: x_S > 0 only if every strict superset type is full
    names = [t[0] for t in types]
    caps = [t[1] for t in types]
    profs = [t[2] for t in types]
    m = len(types)
    found = [False]
    count = [0]

    def rec(i, xs, rem):
        if found[0] or count[0] > 20000:
            return
        if i == m:
            if rem == 0:
                count[0] += 1
                tgt = Counter()
                for x, pr in zip(xs, profs):
                    for f, c in pr.items():
                        tgt[f] += x * c
                if hall_ok(g, tgt):
                    found[0] = True
            return
        S = names[i]
        allowed = all(xs[j] == caps[j] for j in range(i) if S < names[j])
        hi = min(caps[i], rem) if allowed else 0
        for x in range(hi, -1, -1):
            rec(i + 1, xs + [x], rem - x)
            if found[0]:
                return
    rec(0, [], K)
    return found[0], 'checked %d choices' % count[0]


def check_main3341(I, log, maxtests=200):
    n = I.n
    tested = bad = 0
    reps = [int(c[0]) for c in I.classes]
    exp = I.exp
    for p in I.primes:
        # classes of [a] with o(a) = p^alpha
        cyc = {}
        for a in reps:
            t = I.o[a]
            if t > 1 and ppart(t, p) == t:
                key = frozenset(I.gen_class_set(a))
                cyc[key] = t
        alphas = sorted(set(cyc.values()))
        for t in alphas:
            alpha = factorize(t)[p]
            blocks = [k for k, v in cyc.items() if v == t]
            # B = each single block, and the union of all blocks
            Bs = [set(b) for b in blocks]
            if len(blocks) > 1:
                Bs.append(set().union(*blocks))
            for d in divisors(exp):
                if d == 1 or any(q <= p for q in factorize(d)):
                    if d != 1:
                        continue
                for B in Bs:
                    S = sol_struct(I, B, [p], d)
                    ok, info = main3341_feasible(I, S, p, alpha, d)
                    tested += 1
                    if not ok:
                        bad += 1
                        log('  !! main3341 FAILS: p^a=%d d=%d |B|=%d |Sol|=%d (%s)' % (t, d, len(B), len(S), info))
                    if tested >= maxtests:
                        return tested, bad
    return tested, bad


# ------------------------------------------------------------------ Theorem main33 (necessary condition)
def layer_of(m, n_primes):
    """C/G layer of an order m>1: (smallest prime q of m, nu_q(m))."""
    q = min(factorize(m))
    return (q, factorize(m)[q])


def check_main33(I, d, log):
    """Necessary condition for Amiri's Theorem main33 with divisor d: a bijection-type injection
    Sol(1,d,G) -> C_n with divisibility, mapping G-layer (q,k) onto a set Y_(q,k) with
    (2) |L^G| >= |L^C| => L^C subset Y, (3) |L^G| <= |L^C| => Y subset L^C.
    Cosets structure ignored (so failure here refutes main33)."""
    n = I.n
    # G-layers restricted to order | d
    Gl = {}
    for x in range(I.n):
        o = I.o[x]
        if o == 1 or d % o != 0:
            continue
        lam = layer_of(o, None)
        Gl.setdefault(lam, Counter())[o] += 1
    # C-layers
    Cl = {}
    for f in divisors(n):
        if f == 1:
            continue
        Cl.setdefault(layer_of(f, None), Counter())[f] += phi(f)
    # which G-layers exist in main33: (q, k) with q | d and 1 <= k <= nu_q(d)
    lam_list = [(q, k) for q, a in factorize(d).items() for k in range(1, a + 1)]
    sizeG = {lam: sum(Gl.get(lam, Counter()).values()) for lam in lam_list}
    sizeC = {lam: sum(Cl.get(lam, Counter()).values()) for lam in lam_list}
    must = set(lam for lam in lam_list if sizeG[lam] >= sizeC[lam])
    inside = set(lam for lam in lam_list if sizeG[lam] <= sizeC[lam])
    # flow network
    D = nx.DiGraph()
    BIG = 10 ** 6
    tot = 0
    for lam in lam_list:
        for e, c in Gl.get(lam, Counter()).items():
            D.add_edge('s', ('g', lam, e), capacity=c, weight=0)
            tot += c
            for lam2, cc in Cl.items():
                if lam in inside and lam2 != lam:
                    continue
                if lam2 in must and lam2 != lam:
                    continue
                for f, c2 in cc.items():
                    if f % e == 0:
                        D.add_edge(('g', lam, e), ('c', lam2, f), capacity=c, weight=0)
    for lam2, cc in Cl.items():
        for f, c2 in cc.items():
            D.add_edge(('c', lam2, f), 't', capacity=c2, weight=(-1 if lam2 in must else 0))
    if tot == 0:
        return True, ''
    flow = nx.max_flow_min_cost(D, 's', 't')
    val = sum(flow['s'][v] for v in flow['s'])
    sat = all(flow[('c', lam2, f)]['t'] == c2 for lam2 in must for f, c2 in Cl.get(lam2, Counter()).items()
              if ('c', lam2, f) in flow)
    ok = (val == tot) and sat
    info = 'G-layers %s C-layers %s must=%s inside=%s flow=%d/%d sat=%s' % (
        {k: v for k, v in sizeG.items()}, {k: v for k, v in sizeC.items()}, sorted(must), sorted(inside), val, tot, sat)
    return ok, info


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    out = open('amiri_checks_%s.log' % which, 'w')

    def log(s):
        print(s)
        out.write(s + '\n')
        out.flush()
    groups = build(maxn=maxn)
    log('groups: %d' % len(groups))
    for G in groups:
        t0 = time.time()
        I = Info(G)
        oc = G.order_counts()
        line = '%s |G|=%d exp=%d orders=%s' % (G.name, G.n, I.exp, sorted(oc.items()))
        log(line)
        if which in ('all', 'hall'):
            log('  Hall condition of 18.1: %s' % hall_ok(dict(oc), cyclic_counts(G.n)))
        if which in ('all', 'dis'):
            tt, bb = check_prop_dis_v(I, log)
            log('  Prop dis(v): tested %d, failures %d' % (tt, bb))
        if which in ('all', 'm3341'):
            tt, bb = check_main3341(I, log)
            log('  main3341: tested %d, failures %d' % (tt, bb))
        if which in ('all', 'm33'):
            fails = []
            for d in divisors(I.exp):
                if d == 1:
                    continue
                ok, info = check_main33(I, d, log)
                if not ok:
                    fails.append(d)
                    if d == I.exp or len(fails) <= 2:
                        log('  main33 necessary condition FAILS for d=%d: %s' % (d, info))
            log('  main33: d values failing: %s' % fails)
        log('  time %.1fs' % (time.time() - t0))
