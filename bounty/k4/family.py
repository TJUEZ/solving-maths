"""Check the family in README.md by simulating the page literally (uses step from verify.py).
H nondecreasing, H(0)>0, H(a)=a for a>=M; g(a)=a+H(a). From the start below exactly the g(a) are written."""
import random
from verify import step

def start(H, M):
    """(count, number) pairs; H is the list H(0..M-1), M>=1."""
    g = lambda a: a + (H[a] if a < M else a)
    h = lambda i: next(a for a in range(i + 2 + M) if g(a) - a > i)
    return [(g(2*M - h(i)), g(i)) for i in range(2*M)], g

def check(H, stages=25):
    M = len(H)
    ab, g = start(H, M)
    page = [b for a, b in ab for _ in range(a)]
    for n in range(stages + 1):          # after n stages the page holds exactly g(0..2M+n-1)
        if set(page) != {g(a) for a in range(2*M + n)}: return False
        page = step(page)
    return True

if __name__ == "__main__":
    for m in range(1, 7):                # least missing number m
        H = [1 if a + 1 < m else m + 1 for a in range(m + 1)]
        ab, g = start(H, m + 1)
        print("never writes", m, ":", ab, "ok" if check(H) else "FAIL")
    random.seed(1)
    tests = []
    for _ in range(500):
        M = random.randint(1, 9)
        tests.append(sorted(random.randint(1, M) for _ in range(M)))
    print("random H:", sum(map(check, tests)), "of", len(tests), "ok")
