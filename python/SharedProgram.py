"""Demonstration of the shared-representation proof. Requires FusibleDigits.py.
python3 -B SharedProgram.py 49/32
python3 -B SharedProgram.py --test

The output has one pair per gate in chronological order. Index zero
is the initial zero, the first output has index one. Run evaluate on
these pairs independently of membership. Large integer inputs require
at least twice their value in gates. This code is not verified Lean.
"""
from fractions import Fraction
from FusibleDigits import ZERO, integers, append


def evaluate(code):
    values = [Fraction(0)]
    for x, y in code:
        if not (0 <= x < len(values) and 0 <= y < len(values)):
            raise ValueError("invalid address")
        a, b = values[x], values[y]
        if abs(a-b) >= 1:
            raise ValueError("illegal fusion")
        values.append((a+b+1)/2)
    return values[-1]


def program(x):
    """Return gate pairs for x or None if x is not fusible."""
    x = Fraction(x)
    q = x.denominator
    if x < 0 or q & (q-1):
        return None
    k = q.bit_length()-1
    n, r = divmod(x.numerator, q)
    a = min(n, k)
    root = integers(a + int(bool(r)))
    rem = q-r if r else 0
    while rem:
        j = rem.bit_length()-1
        root = append(root, k-j)
        if root is None:
            return None
        rem -= 1 << j
    gates = [None]
    heights = [0]
    cache = {}

    def gate(i, j):
        pair = (min(i, j), max(i, j))
        if pair not in cache:
            cache[pair] = len(gates)
            gates.append(pair)
            heights.append(1+max(heights[i], heights[j]))
        return cache[pair]

    def wall(i):
        h = gate(i, i)
        return gate(h, h)

    def unit(d):
        z = 0
        for _ in range(d):
            z = gate(0, z)
        return z

    def prepare(i, depth):
        # Copy a longest path, raising just its bottom leaf.
        if heights[i] > depth:
            raise ValueError("insufficient precision")
        if heights[i] == depth:
            return i
        path = []
        while i:
            l, r = gates[i]
            if heights[r] > heights[l]:
                l, r = r, l
            path.append(r)
            i = l
        v = unit(depth-len(path))
        for sibling in reversed(path):
            v = gate(v, sibling)
        return v

    # back[z] is a linked list of prepared operands in application order.
    # Every old record and its continuation can be shared without change.
    tip, back = {ZERO: 0}, {}
    todo = [root]
    while todo:
        z = todo.pop()
        if z in tip:
            continue
        deps = [u for u in (z.parent, z.state) if u is not None and u not in tip]
        if deps:
            todo.append(z)
            todo.extend(deps)
            continue
        if z.last == 0:
            tip[z] = wall(tip[z.state])
            back[z] = None
            continue
        p = z.parent
        link = back[p]
        if z.state is None:
            v = unit(z.last-p.shift)
        else:
            if z.shift != p.shift:
                c = prepare(tip[p.state], z.last-p.shift-1)
                link = (c, link)
            back[z] = link
            v = wall(tip[z.state])
        while link:
            c, link = link
            v = gate(c, v)
        tip[z] = v
    out = tip[root]
    for _ in range(n-a):
        out = wall(out)
    if len(gates)-1 > 2*n + 2*k*(k+1)**2 + 2:
        raise ValueError("gate budget exceeded")
    # Keep only the ancestors of the requested output.
    used = {out}
    for i in range(out, 0, -1):
        if i in used:
            used.update(gates[i])
    ids, code = {0: 0}, []
    for i in range(1, out+1):
        if i in used:
            b, c = gates[i]
            code.append((ids[b], ids[c]))
            ids[i] = len(code)
    return code


def test():
    # Independent finite oracle. Bit j records feasibility at j/2^h
    # for trees of height at most h, with both children at height <= h-1.
    mask, count, ok = 1, 0, 0
    for h in range(1, 11):
        u = 1 << (h-1)
        old, mask = mask, 1
        for i in range(old.bit_length()):
            if (old >> i) & 1:
                mask |= (old & ((1 << (i+u))-(1 << max(0,i-u+1)))) << (i+u)
        for p in range(h*u+1):
            x = Fraction(p, 2*u)
            code = program(x)
            assert (code is not None) == bool((mask >> p) & 1), x
            count += 1
            if code is not None:
                assert evaluate(code) == x, x
                ok += 1
    print(count, "grid inputs checked against finite trees,", ok, "programs replayed")
    for x in [Fraction(49,32),Fraction(20001,128),Fraction(1)-Fraction(1,2**100),
              Fraction(300)+Fraction(9,2**101),Fraction(200)]:
        c = program(x)
        assert evaluate(c) == x
        print(x, len(c), "gates")
    for x in [-1, Fraction(1,3), Fraction(17,16)]:
        assert program(x) is None


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['--test']:
        test()
    else:
        for arg in sys.argv[1:]:
            x = Fraction(arg)
            c = program(x)
            if c is None:
                print(x, "is not fusible")
            else:
                print(c)
                print("Output", evaluate(c), "using", len(c), "gates")
