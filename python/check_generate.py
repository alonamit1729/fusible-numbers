"""Check relative-address generation against an independent finite tree
oracle. Limits avoid exponentially long outputs on binary integers."""
from fractions import Fraction as F
import subprocess
from FusibleDigits import is_fusible
from SharedProgram import program

def corpus():
    vals = {}
    mask = 1
    for h in range(1,9):
        u = 1 << (h-1)
        old, mask = mask, 1
        for i in range(old.bit_length()):
            if old >> i & 1:
                mask |= (old & ((1 << (i+u))-(1 << max(0,i-u+1)))) << (i+u)
        for p in range(h*u+1):
            x = F(p,2*u)
            ans = bool(mask>>p&1)
            assert vals.setdefault(x,ans)==ans
    print(len(vals),'distinct finite-height oracle cases',flush=True)
    for x,ans in vals.items():
        yield x.numerator,x.denominator,ans
    for p,q in [(-1,2),(0,24),(3,7),(99,96),(49,32),(200,1),(20001,128),
                (2**30-1,2**30),(100*2**32+9,2**32)]:
        yield p,q,is_fusible(F(p,q))

tests = list(corpus())
inputs = ''.join(f'{a} {b}\n' for a,b,_ in tests)
def check(lines, compact=True):
    assert len(lines)==len(tests)
    yes = 0
    for (a,b,ok),line in zip(tests,lines):
        x = F(a,b)
        assert is_fusible(x)==ok and (line!='none')==ok, (x,ok,line)
        if not ok:
            continue
        yes += 1
        dst,*pairs=line.split()
        V = [F(0)]
        for p in pairs:
            i,j = map(int,p.split(','))
            assert 0<=i<len(V) and 0<=j<len(V)
            u,v = V[-1-i],V[-1-j]
            assert abs(u-v)<1
            V.append((u+v+1)/2)
        assert 0<=int(dst)<len(V) and V[-1-int(dst)]==x
        if compact:
            assert dst=="0" and len(V)==len(set(V)) and max(V)==x
            live={len(pairs)}
            for r in range(len(pairs),0,-1):
                assert r in live
                for u in map(int,pairs[r-1].split(',')):
                    live.add(r-1-u)
            assert live==set(range(len(V)))
        k=x.denominator.bit_length()-1
        assert len(pairs)<=2*int(x)+2+2*k*(k+1)**2
        if (a,b,ok) in tests[-9:]:
            print(x,len(pairs),'gates. Python demonstration uses',len(program(x)))
    print(yes,'legal programs independently replayed;',len(lines)-yes,'rejections')
if __name__=='__main__':
    import sys
    args=sys.argv[1:]
    assert args in [[],['raw']]
    p=subprocess.run(['lake','env','lean','--run','Generate.lean',*args],input=inputs,
                     text=True,stdout=subprocess.PIPE,check=True)
    check(p.stdout.splitlines(),not args)
