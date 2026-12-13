"""Check a size upper bound for fusible numbers with integer operations.
A code is in Lean order, newest first, with index 0 the latest result.
The self-fusion suffix is never expanded. No optimizer or membership test.
"""
from math import gcd


def verify(a: int, q: int, budget: int, code: list, repeats: int) -> bool:
    if any(type(i) is not int for i in (a, q, budget, repeats)):
        return False
    if q <= 0 or a < 0 or repeats < 0 or not isinstance(code, list):
        return False
    m = len(code)
    k = (q // gcd(a, q)).bit_length() - 1
    if m + repeats > budget or m > 4 * (2 + 2 * k * (k + 1)**2):
        return False
    # One exact grid, with m bits after the binary point. Before gate
    # j the integer registers are all divisible by 2**(m+1-j).
    scale = 1 << m
    regs = [0]
    for pair in reversed(code):
        if not isinstance(pair, (tuple, list)) or len(pair) != 2:
            return False
        if any(type(i) is not int or not 0 <= i < len(regs) for i in pair):
            return False
        x, y = (regs[-1-i] for i in pair)
        if abs(x-y) >= scale:
            return False
        total = x + y + scale
        if total % 2:
            return False
        regs.append(total // 2)
    return 2*a*scale == q*(2*regs[-1] + repeats*scale)


if __name__ == "__main__":
    # 1/2, 1, 5/4, 13/8 and a long suffix.
    N = 10**100
    P = [(0,1), (0,1), (0,0), (0,0)]
    assert verify(8*N+5, 8, 2*N+2, P, 2*N-2)
    assert not verify(8*N+5, 8, 2*N+1, P, 2*N-2)
    # At distance exactly one, 0 and 1 would produce 1 again.
    assert not verify(1, 1, 3, [(0,2),(0,0),(0,0)], 0)
    assert verify(0, 7, 0, [], 0)
    assert not verify(0, 0, 0, [], 0)
    print("Integer certificate checks passed")
