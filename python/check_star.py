"""Independent arithmetic checks for the 18:15 results. Python 3, standard library."""
from fractions import Fraction
from math import gcd


def depth(k):
    d = 0
    while k > 1:
        d += 1
        k = k.bit_length()-1
    return d


def check_threshold():
    for k in range(1, 65538):
        b = 2
        j = 0
        while b <= k:
            j += 1
            b = 2**b
        assert depth(k) == j
    print('Iteration counts agree with tower thresholds at 0 through 65537.')


def check_fib():
    u, v = 3, 5
    for n in range(1025):
        assert gcd(u, v) == 1 and 2*u > v and 4*u < 3*v
        w = u.bit_length()+v.bit_length()
        a, b, c = u, v, 0
        while b:
            c += 1
            a, b = b, a % b
        assert n+2 <= w <= 4*n+7
        assert 2*n <= c <= 2*w and 16*c*w*(w+1) >= 32*n**3
        u, v = u+v, u+2*v
    print('1025 Fibonacci witnesses passed, including n = 0.')


def check_fibres():
    # Enumerate all legal values at height at most k in units of 2^-k.
    # At height k-1 the scale is u. A pair i,j contributes i+j+u.
    grid = 1
    cases = 0
    misses = 0
    for k in range(1, 13):
        u = 2**(k-1)
        todo, result = grid, 1
        while todo:
            i = (todo & -todo).bit_length()-1
            todo &= todo-1
            result |= (grid & ((1 << (i+u)) - (1 << max(0, i-u+1)))) << (i+u)
        grid = result
        prev = 0
        for j in range(1, k*u+1):
            if grid >> j & 1:
                if j-prev > 1:
                    y = Fraction(j, 2*u)
                    d = y.denominator.bit_length()-1
                    # Between non-adjacent ticks there are rejected inputs.
                    # Gaps of length one tick are deliberately excluded.
                    assert d < k and j-prev == 2**(k-d)
                    assert prev % 2**(k-d+1) == 0
                    assert sum(t%2 for t in range(prev+1, j)) == 2**(k-d-1)
                    cases += 1
                    misses += j-prev-1
                prev = j
            else:
                assert j//(2*u) < min(k.bit_length()-1, depth(k)+3)
    print('Nontrivial fibres and rejected grid points through height 12:', cases, misses)


if __name__ == '__main__':
    assert depth(0) == 0
    check_threshold()
    check_fib()
    check_fibres()
