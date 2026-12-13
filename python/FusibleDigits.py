"""Companion to On several questions of Erickson, Nivasch and Xu
concerning fusible numbers, by Alon Amit and ChatGPT.

Standard Python 3.10+. Run python3 FusibleDigits.py for exact finite tests.
The iterative implementation maintains immutable linked records. See
weak_dyadic(p,k), is_fusible(r), and ceiling(r, strict=False). The last
function can have enormous outputs. Inputs are exact, not floating point.
"""
from fractions import Fraction
from dataclasses import dataclass
from typing import Optional

@dataclass(frozen=True, slots=True, eq=False)
class Record:
    top: int                 # integer endpoint of the unit
    last: int                # last bit position, zero on the empty prefix
    parent: Optional['Record']
    state: Optional['Record']  # None = exhausted
    shift: int

ZERO = Record(0, 0, None, None, 0)

def integers(n):
    a = ZERO
    for i in range(1, n+1):
        a = Record(i, 0, None, a, 0)
    return a

def append(a, j):
    """Subtract 2^-j by appending one bit. Return None on rejection."""
    pending = []
    while True:
        assert a.top and j > a.last
        s = a.state
        if s is None:
            assert not pending
            return None
        if s is ZERO:
            out = Record(a.top, j, a, None, a.shift)
            break
        b = j-a.shift
        assert b > s.last
        if s.state is not None:                   # limit
            pending.append((a, j, a.shift))
            a, j = s, b
        else:                                     # isolated, carry
            pending.append((a, j, a.shift+1))
            h = s.last
            while h and s.last == h:
                s = s.parent
                h -= 1
            if h == 0:
                out = s.state                     # integer s.top - 1
                break
            a, j = s, h
    for a, j, shift in reversed(pending):
        out = Record(a.top, j, a, out, shift)
    return out

def weak_dyadic(p, k):
    """Least fusible >= p/2^k. Return the numerator on the same grid."""
    if k < 0:
        raise ValueError('k must be nonnegative')
    if p <= 0:
        return 0
    n, r = divmod(p, 1 << k)
    if not r or n >= k:
        return p
    a = integers(n+1)
    rem = (1 << k)-r
    while rem:
        i = rem.bit_length()-1
        b = append(a, k-i)
        if b is None:
            return p+rem
        a = b
        rem -= 1 << i
    return p

def is_fusible(r):
    r = Fraction(r)
    q = r.denominator
    return q & (q-1) == 0 and weak_dyadic(r.numerator, q.bit_length()-1) == r.numerator

def ceiling(r, strict=False):
    """Least fusible >= r (or > r if strict); use with care!"""
    r = Fraction(r)
    if r < 0:
        return Fraction(0)
    if not strict and is_fusible(r):
        return r
    n = r.numerator // r.denominator
    a = integers(n+1)
    num, den = (n+1)*r.denominator-r.numerator, r.denominator
    j, pref = 0, 0
    while True:
        j += 1
        num *= 2
        bit = int(num > den)  # nonterminating expansion
        num -= bit*den
        pref = 2*pref+bit
        if bit:
            a = append(a, j)
            assert a is not None
            if a.state is None:
                return n+1-Fraction(pref, 1 << j)

def test(kmax=12):
    # Legal full binary trees of height <= k on mesh 2^-k.
    # An integer mask encodes the attained numerators by its set bits.
    mask, count = 1, 0
    for k in range(1, kmax+1):
        q = 1 << (k-1)
        new = 1
        todo = mask
        while todo:
            i = (todo & -todo).bit_length()-1
            todo &= todo-1
            lo = max(0, i-q+1)
            legal = mask & ((1 << (i+q))-(1 << lo))
            new |= legal << (i+q)
        mask = new
        assert mask.bit_length() == k*q+1
        for p in range(k*q, -1, -1):
            if (mask >> p) & 1:
                nxt = p
            assert weak_dyadic(p,k) == nxt, (p,k,nxt)
            count += 1
        print('height', k, 'values', mask.bit_count())
    print(count, 'grid comparisons passed')
    for n, d in enumerate((1, 3, 10)):
        assert ceiling(n,True) == n+Fraction(1,2**d)
        for i in range(1,2**(d+1)):
            assert is_fusible(n+Fraction(i,2**(d+1))) == (i != 1)
    assert ceiling(Fraction(5,4),True) == Fraction(21,16)
    assert ceiling(Fraction(17,16)) == Fraction(9,8)
    assert ceiling(Fraction(16,15)) == Fraction(9,8)
    print('gap and ceiling examples passed')


def extended_checks(k=13):
    """Check the ordinal coding and strict ceilings using legal-tree grids.

    CNFs are tuples of (exponent, coefficient), recursively. Python's tuple
    comparison is then ordinal comparison. All grid queries are at or below
    k/2, where height interpolation guarantees completeness of the grid.
    """
    from bisect import bisect_right
    from functools import lru_cache

    mask = 1
    for level in range(1, k+1):
        unit = 1 << (level-1)
        new = 1
        while_mask = mask
        while while_mask:
            i = (while_mask & -while_mask).bit_length()-1
            while_mask &= while_mask-1
            partners = mask & ((1 << (i+unit))-(1 << max(0,i-unit+1)))
            new |= partners << (i+unit)
        mask = new
    q = 1 << k
    values = [i for i in range(k*q//2+1) if (mask >> i) & 1]
    grid = set(values)

    @lru_cache(None)
    def rank(i):
        if i == 0:
            return (((),1),)
        if i < q:
            return (((),k-(q-i).bit_length()+2),)
        n = (i-1)//q
        return code(n*q,(n+1)*q-i)

    def code(a, deficit):
        if not deficit:
            return ((rank(a),1),)
        d = 1 << (deficit.bit_length()-1)
        pos = k-d.bit_length()+1
        if a == 0:
            assert d == deficit
            return (((),pos),)
        weight = a & -a
        assert weight >= 2*d
        # A positive limit admits subtraction of half its last weight.
        # At an isolated point the predecessor is a full weight away.
        if a-weight//2 in grid:
            b, tail = a-d, deficit-d
        else:
            b, tail = a-weight, 2*(deficit-d)
        assert b in grid
        if not tail:
            return ((rank(b),pos+1),)
        return ((rank(b),pos),)+code(b,tail)

    @lru_cache(None)
    def norm(t):
        return max([0]+[max(c,norm(r)) for r,c in t])

    old = ()
    for i in values:
        r = rank(i)
        assert old < r and norm(r) <= max(0,k-(i & -i).bit_length()+1)+1
        old = r
    print(len(values),'ordinal comparisons and coefficient checks passed')

    # A missing grid point has empty open adjacent cells by rounding.
    # Therefore the next grid value really is the next fusible here.
    count = 0
    for i in range(3*q):
        if i not in grid:
            assert ceiling(Fraction(i,q),True) == Fraction(values[bisect_right(values,i)],q)
            count += 1
    for den in range(3,170,2):
        for p in range(1,3*den):
            u = Fraction(p,den)
            if u.denominator == 1:
                continue
            v = p*q//den
            if v not in grid and v+1 not in grid:
                assert ceiling(u,True) == Fraction(values[bisect_right(values,v)],q)
                count += 1
    print(count,'strict successor checks passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so all checks are enabled.')
    test()
    extended_checks()
