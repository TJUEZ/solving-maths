"""Kimberling problem 4 ("A Hard Count"), literal simulation of the page.
step(page): count everything written so far, then write the counts and the counted numbers."""
from collections import Counter
def step(page):
    c = Counter(page)
    return page + list(c.values()) + list(c.keys())
def values(a, b, n):
    page = list(a) + list(b)
    for _ in range(n): page = step(page)
    return page
if __name__ == "__main__":
    p = [1]                      # reproduces the rows on Kimberling's page
    for _ in range(6):
        print(sorted(Counter(p).items())); p = step(p)
    print("four 1s and one 2:")
    p = [1, 1, 1, 1, 2]
    for _ in range(5):
        print(sorted(Counter(p).items())); p = step(p)
