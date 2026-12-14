"""Supplementary tests of the jump construction, independent of Lean.
Run with python3 -B check_jump.py. Integer indices are one-based.
Python list access costs differ from the sequential Lean cost model.
"""
from fractions import Fraction
from FusibleDigits import weak_dyadic, ceiling


class Store:
    def __init__(self, h):
        # top, last, shift, parent, state
        self.rows = [(0, 0, 0, 0, None)]
        self.jobs = [(0, 0)]
        self.lookups = self.rollback = 0
        for i in range(h):
            self.save(i+1, 0, 0, i, i)

    def hop(self, i, d):
        if not d:
            return self.rows[i][3], 0
        if self.rows[i][1] == d:
            return self.jobs[i]
        return i, d

    def save(self, top, last, shift, parent, state):
        i = len(self.rows)
        assert 0 <= parent < i and (state is None or 0 <= state < i)
        job = self.hop(parent, last-1) if last else (parent, 0)
        self.jobs.append(job)
        self.rows.append((top, last, shift, parent, state))
        return i

    def carry(self, i):
        # Compare against a full walk whenever the algorithm needs a carry.
        d = self.rows[i][1]
        ans = self.jobs[i]
        self.lookups += 1
        while d and self.rows[i][1] == d:
            self.rollback += 1
            i = self.rows[i][3]
            d -= 1
        assert ans == ((i, d) if d else (self.rows[i][3], 0))
        return ans

    def insert(self, i, j):
        h, last, c, _, child = self.rows[i]
        assert j > last
        if child is None:
            return None
        if child == 0:
            return self.save(h, j, c, i, None)
        if self.rows[child][4] is None:
            c += 1
            a, d = self.carry(child)
            z = self.insert(a, d) if d else a
        else:
            z = self.insert(child, j-c)
        assert z is not None
        return self.save(h, j, c, i, z)


def query(t, strict=False):
    t = Fraction(t)
    if t < 0:
        return Fraction(0), None
    n, r = divmod(t.numerator, t.denominator)
    q = t.denominator
    k = q.bit_length()-1
    s = strict or q != (1 << k)
    if not s and n >= max(0, k.bit_length()-1):
        return t, None
    i = num = n+1
    db = Store(i)
    rem = q-r
    j = 0
    while (db.rows[i][4] is not None if s else j < k):
        j += 1
        rem *= 2
        num *= 2
        if rem > q or (not s and rem == q):
            rem -= q
            b = db.insert(i, j)
            if b is not None:
                i = b
                num -= 1
    assert n+1 <= (j+1).bit_length()-1
    assert len(db.rows)-1 <= (j+1)*(n+1)
    return Fraction(num, 1 << j), db


def check():
    # Exact tree closure on the grid, using only |a-b| < 1.
    mask, count, lookups, pops = 1, 0, 0, 0
    for k in range(1, 12):
        u = 1 << (k-1)
        new, todo = 1, mask
        while todo:
            i = (todo & -todo).bit_length()-1
            todo &= todo-1
            lo = max(0, i-u+1)
            new |= (mask & ((1 << (i+u))-(1 << lo))) << (i+u)
        mask = new
        misses = [set(), set(), set()]
        for p in range(k*u, -1, -1):
            if mask >> p & 1:
                nxt = p
            x = Fraction(p, 2*u)
            y, db = query(x)
            assert y == Fraction(nxt, 2*u) == Fraction(weak_dyadic(p, k), 2*u)
            count += 1
            if db:
                lookups += db.lookups
                pops += db.rollback
            n = p // (2*u)
            if n < 3 and p%2 and x != y:
                z, _ = query(x, True)
                assert y == z and 2*y.denominator <= x.denominator
                misses[n].add(y.denominator.bit_length()-1)
        for n, first in enumerate((1, 3, 10)):
            if 2*(n+1) <= k:
                assert misses[n] == set(range(first, k))
    print('Tree/grid checks, cached carries, parent steps avoided:', count, lookups, pops)
    # Keep strict queries below two for bounded output sizes.
    for q in range(1, 25):
        for p in range(-2, 2*q):
            x = Fraction(p, q)
            a = query(x)[0]
            b = query(x, True)[0]
            assert a == ceiling(x) and b == ceiling(x, strict=True)
            if x >= 0 and x.denominator & (x.denominator-1) == 0:
                assert (a == x) == (2*x.denominator <= b.denominator)
                assert (a != x) == (2*b.denominator <= x.denominator)
    print('Rational comparisons passed.')
    print('k, n, rows, maximum rows, carry count, full-walk parent steps')
    for i in range(1, 14):
        k, n = 1 << i, i-1
        x = n + Fraction(1, 1 << k)
        y, db = query(x)
        print(k, n, len(db.rows)-1, (k+1)*(n+1), db.lookups, db.rollback)


if __name__ == '__main__':
    check()
