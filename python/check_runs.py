"""Independent arithmetic and allocation checks on the lower-bound family.
Use Python 3.10+ after verify.sh. No changes to the companion on disk."""
from fractions import Fraction
from pathlib import Path
import re
import FusibleDigits as fd

def trace(j, strict):
    k=2*j+3
    a=2-Fraction(1,2**j)
    t=a+Fraction(1,2**k)
    z=t+Fraction(1,2**(k+1))
    assert fd.is_fusible(t) and fd.ceiling(t)==t
    assert fd.ceiling(a,True)==t and fd.ceiling(t,True)==z
    old=fd.Record
    rows=0
    def count(*args):
        nonlocal rows
        rows+=1
        return old(*args)
    fd.Record=count
    try:
        rec=fd.integers(2)
        def rate(s,h):return 16*(h+1)*(s+h+1)
        ticks=rate(0,2)
        left=2-t
        for i in range(1,k+strict+1):
            ticks+=rate(rows,rec.top)
            left*=2
            take=left>1 if strict else left>=1
            before=rows
            if take:
                left-=1
                rec=fd.append(rec,i)
                assert rec is not None
            if j<i<=2*j+2: assert rows>before
        assert rec.state is None and ticks>=8*(j+2)**2
        return k+strict,rows,ticks
    finally:
        fd.Record=old

if __name__=='__main__':
    data=Path('verification.txt').read_text()
    # QuickExamples also prints six-field tuples. Select a complete suite.
    pat=r'\((\d+), (\d+), (\d+), (\d+), (\d+), true\)'
    blocks=re.findall(r'^\[\([^][]*?\)\]$',data,re.M)
    (rows,)=[v for block in blocks if len(v:=re.findall(pat,block))==36]
    assert len(rows)==36,len(rows)
    for idx,row in enumerate(rows):
        j,k,r,c,price=map(int,row)
        assert j==idx//3+1 and trace(j,idx%3==2)==(k,r,c)
        if j>=3:
            # Test the largest N with floor(N/16)=j.
            n=16*(j+1)-1
            assert (n+1)**2*(n+1).bit_length()<=price
    print('36 Lean records agree on depth, row allocation and visit charge.')
    for j in range(13,101):
        for s in [False,True]:trace(j,s)
    print('Additional strict and weak traces agree with the predicted suffix and successor through j=100.')
