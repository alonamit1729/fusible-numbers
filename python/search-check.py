"""Independent finite reference checks on ENX Table 1 and corrected Table 3.
Pure standard library. No Lean theorem relies on this test or the Python scanner.
"""
from fractions import Fraction as Q
from collections import Counter
from FusibleDigits import ceiling

events = Counter()


def search(root, strict, memo):
    cache = {}
    calls = 0

    def visit(r):
        nonlocal calls
        calls += 1
        if r < 0 or (not strict and r == 0):
            return Q(0)
        if memo and r in cache:
            events['hit'] += 1
            return cache[r]
        y, best = r, None
        while True:
            u = 2*r-y-1
            x = visit(u)
            if not strict and x == u:
                events['exact first'] += 1
                best = r
                break
            v = 2*r-x-1
            b = visit(v)
            if not strict and b == v:
                events['exact second'] += 1
                best = r
                break
            assert abs(b-x) < 1
            cand = (x+b+1)/2
            if best is None or cand < best:
                best = cand
            y = b-Q(1,b.denominator)
            if b == 0:
                assert y == -1
                events['zero reset'] += 1
            if y == r-Q(1,2):
                events['strict equality stop' if strict else 'weak equality repeat'] += 1
            if y < r-Q(1,2) or (strict and y == r-Q(1,2)):
                break
            events['repeat'] += 1
        if memo:
            cache[r] = best
        return best

    return visit(root), calls


def width(t):
    w = Q(1)
    assert 0 < t <= w
    while w/2 >= t:
        w /= 2
    return w


def corrected(t):
    if t < 0:
        return Q(0)
    if t < 1:
        return 1-width(1-t)/2
    y = corrected(t-1)
    c = y+Q(1,y.denominator)-width(y+1-t)
    z = corrected(2*t-c-1)
    assert c <= z < c+1
    return (c+z+1)/2


samples = sorted({Q(n,d) for d in [1,2,3,5,7,8,16,31,64] for n in range(-1,7*d//4+1)} | {Q(2)})
for t in samples:
    s, i = search(t, True, False)
    w, j = search(t, False, False)
    z, c = search(t, False, True)
    assert s == ceiling(t,True) == corrected(t), t
    assert z == w == ceiling(t), t
    if t.denominator & (t.denominator-1):
        assert (s,i) == (w,j)
    elif t >= 0:
        p = t.numerator
        assert j <= 3**(p+1) and c <= 1+2*(p+1)**2
for j in range(8):
    t = Q(2**j)
    assert search(t,False,False) == (t,2**j+1)
print(len(samples), 'distinct inputs agree with digit scan. Integer counts also checked.')
print(dict(events))
