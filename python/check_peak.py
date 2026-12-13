"""Finite sanity checks for grid extrema, independent of ordinal arithmetic.
Generate values by height from the original strict tree rule. Restrict to
values at most 2, which is safe since both children are strictly smaller.
The height cap is only for the tests, never used by the Lean theorem.
"""
from fractions import Fraction as Q
import FusibleDigits as fd

def rows(cut):
    last = {Q(0)}
    ans = {Q(0): 0}
    for h in range(1, cut+1):
        prev = set(ans)
        new = {(x+y+1)/2 for x in last for y in prev
               if abs(x-y) < 1 and x+y <= 3}
        ans.update(dict.fromkeys(new, h))
        last = new
    return ans

def checks():
    import bisect
    cap = 14
    heights = rows(cap)
    values = sorted(heights)
    total = 0
    miss = 0
    for n in (0,1):
        for j in range(6):
            u = n+1-Q(1, 1<<j)
            cs = [Q(r,1<<j) for r in range((n+1)<<j)]
            good = [x for x in cs if x in heights]
            assert u in good
            assert heights[u] == (j if n==0 else 2*j+2)
            lengths = {}
            for x in cs:
                total += 1
                miss += (x not in heights)
                assert (x in heights) == fd.is_fusible(x)
                y = values[bisect.bisect_right(values,x)]
                assert fd.ceiling(x,True)==y
                lengths[x] = y.denominator.bit_length()-1
                if x in heights:
                    assert heights[x]<cap
                    assert y-x == Q(1,1<<(heights[x]+1))
                else:
                    assert lengths[x]<=j
            assert [x for x in cs if lengths[x]==max(lengths.values())] == [u]
            if j:
                v = n+1-Q(1, 1<<(j-1))
                assert lengths[v] == max(lengths[x] for x in cs if x!=u)
            closed = good+[Q(n+1)]
            peaks = [x for x in closed if heights[x]==max(heights[z] for z in closed)]
            if n==1:
                assert peaks == [Q(2) if j<=3 else u]
            if n==0 and j==2:
                assert peaks == [Q(3,4),Q(1)]
            print('n',n,'j',j,'last',u,'max height',heights[u],'closed winners',*peaks)
    print('OK,',len(values),'tree values through height',cap,
          'and',total,'grid queries including',miss,'nonmembers.')
if __name__ == '__main__':
    checks()
