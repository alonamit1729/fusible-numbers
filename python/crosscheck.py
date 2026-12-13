"""Run after lake build. Smoke tests only. No proof depends on them."""
from fractions import Fraction
from subprocess import check_output
from FusibleDigits import ceiling, is_fusible
from bisect import bisect_left, bisect_right

# Enumerate values at height at most 10, discarding values above two.
# Each legal parent exceeds both children, so the truncation is safe.
grid = {0}
for h in range(10):
    m = 2**h
    grid = {0} | {a+b+m for a in grid for b in grid
                  if abs(a-b)<m and a+b+m <= 4*m}
values = sorted(Fraction(a,1024) for a in grid)
rows = check_output(['lake','env','lean','--run','Crosscheck.lean'],text=True)
count = hits = missing = 0
for line in rows.splitlines():
    a,b,flag,c,d,e,f = line.split()
    t,w,s = [Fraction(int(i),int(j)) for i,j in [(a,b),(c,d),(e,f)]]
    assert (flag=='true', w, s) == (is_fusible(t), ceiling(t), ceiling(t,True)), line
    count += 1
    if (1024*t).denominator == 1 and t>=0:
        assert (flag=='true') == (t in values) and w == values[bisect_left(values,t)], line
        hits += 1
        if t not in values:
            assert s == values[bisect_right(values,t)], line
            missing += 1
assert count==sum(2*d+2 for d in [1,2,3,5,7,16,31,63,127,1024])
print(count,'rational inputs agreed with Python, including weak and strict answers.')
print(hits,'membership and weak comparisons against legal trees and',missing,'strict comparisons at missing grid points.')
