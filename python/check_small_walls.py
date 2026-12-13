"""Bounded cross-check of the small endpoints, independent of the digit code.
Use integer units of 2^(-depth) and reject operand distances exactly one.
No inference from the cap to a theorem about unbounded trees.
"""
from fractions import Fraction

def trees(depth):
    scale=1 << depth
    bound=2*scale+scale//1024
    last={0}
    heights={0:0}
    for i in range(1,depth+1):
        nxt=set()
        for x in last:
            for y in heights:
                if abs(x-y)>=scale or x+y+scale>2*bound:
                    continue
                assert (x+y+scale)%2==0
                nxt.add((x+y+scale)//2)
        heights.update(dict.fromkeys(nxt,i))
        last=nxt
    return {Fraction(x,scale):h for x,h in heights.items()}

def main():
    depth=14
    h=trees(depth)
    print('Distinct values through height',depth,'up to 2049/1024:',len(h))
    for i in range(6):
        x=2-Fraction(1,2**i)
        assert h[x]==2*i+2
        print('i',i,'tip',x,'height',h[x])
    y=min(x for x in h if x>2)
    assert h[2]==9 and y==Fraction(2049,1024)
    print('height at 2:',h[2], 'next value:',y,'reciprocal:',1/(y-2))
    # Direct F_2 arithmetic and two of the three iterates of F_2 at 3.
    f=lambda t:t*2**t
    assert f(2)==8 and f(2)<1/(y-2)<f(f(3))
    print('F_2(2) =',f(2),'and F_2(F_2(3)) =',f(f(3)))
    print('All bounded checks passed.')
if __name__=='__main__':
    main()
