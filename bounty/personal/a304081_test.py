"""Independent check of representation counts against OEIS A304081 data."""
isprime = lambda n: n > 1 and all(n % d for d in range(2, int(n**.5) + 1))
squarefree = lambda n: all(n % (d * d) for d in range(2, int(n**.5) + 1))
def a(n):
    c, i = 0, 1 + n % 2
    return sum(1 for k in range(60) for m in range(30)
               if (s := 2**k + i*5**m) < n - 2 and isprime(n - s) and squarefree(s))
data = [0,0,0,0,0,1,0,2,1,3,1,2,2,2,1,3,3,3,2,4,2,3,2,5,2,4,2,3,3,3,2,4,3,5,1,7,4,4,3,7]
assert [a(n) for n in range(1, 41)] == data
print("matches OEIS for n = 1..40")
