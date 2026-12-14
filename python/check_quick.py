"""Independent strict-query price reconstruction for one Fibonacci subsequence.
Run with python3 -B check_quick.py. This is a regression test only."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import re
import FusibleDigits as fd

def stein_steps(a,b):
    i=0
    while a and b:
        if a%2==0:
            a//=2
            if b%2==0: b//=2
        elif b%2==0: b//=2
        elif a>b: a=(a-b)//2
        else: b=(b-a)//2
        i+=1
    return i

def euclid_steps(a,b):
    i=0
    while a:
        a,b=b%a,a
        i+=1
    return i

def pair(j):
    a,b=1,2
    for _ in range(6*j+2): a,b=b,a+b
    return a,b

def prices(j):
    x,y=pair(j)
    assert gcd(x,y)==1 and y%2==1 and y>1
    t=Fraction(x,y)
    assert Fraction(1,2)<t<Fraction(3,4)
    assert not fd.is_fusible(t) and fd.ceiling(t,True)==fd.ceiling(t)==Fraction(3,4)
    w=x.bit_length()+y.bit_length()
    # The deficit begins .01. At height one the scan emits a zero,
    # then consumes the one at state zero. The result is 3/4.
    ticks=16*2*2+2*16*2*3
    common=2*(w*(w+1)+w)+2*(w+1)+(w+3)
    def cost(a,b,u,binary):
        if binary: return 2*u*stein_steps(b,a)+2*u*(u+1)
        return (euclid_steps(b,a)+2)*u*(u+1)
    def price(binary):
        W=2*(w+4)
        cells=common+cost(x,y,w,binary)+cost(3,4,w+3,binary)
        wide=(128 if binary else 32)*(w+4)
        return 16*cells+32*W*(W+wide+1)+32*4*ticks
    return j,w,3,4,price(True),price(False)

if __name__=='__main__':
    log=Path('verification.txt').read_text()
    for j in [0,1,3,6,9]:
        row=prices(j)
        assert str(row) in log,row
        print('Matches Lean strict-query example',row)
    rows=[prices(j) for j in range(101)]
    print('First strict-query saving in reconstructed sample j=0..100',next(r for r in rows if r[4]<r[5]))
    print('Reconstruction only for j=100',rows[-1])
