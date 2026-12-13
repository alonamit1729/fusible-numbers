"""BFS independently enumerates all distinct register sets up to size 7.
The huge cases test replay and compression only, except when we can
certify the minimum by the magnitude or precision bound."""
from fractions import Fraction as F
from certificate import verify
from itertools import combinations_with_replacement
import ast, subprocess
states = {frozenset({F(0)})}
best = {F(0): 0}
for m in range(1,8):
    new = set()
    for s in states:
        for a,b in combinations_with_replacement(s,2):
            if abs(a-b)>=1: continue
            x=(a+b+1)/2
            if x in s: continue
            new.add(s | {x})
            best.setdefault(x,m)
    states=new
print(len(best),'distinct BFS outputs',flush=True)
cases=list(best)+[F(-1),F(1,3),F(1,4),F(17,16),F(5,8)]
large=10**100
cases += [large+F(j,16) for j in range(16)]
data=''.join(f'{3*x.numerator} {3*x.denominator}\n' for x in cases)
out=subprocess.run(['lake','env','lean','--run','PackedExamples.lean'],
  input=data,text=True,stdout=subprocess.PIPE,check=True).stdout.splitlines()
assert len(out)==len(cases)
for x,line in zip(cases,out):
    if x not in best and x<large:
        assert line=='none',(x,line)
        continue
    count,gates=line.split(' ',1)
    d=int(count)
    P=ast.literal_eval(gates)
    assert verify(3*x.numerator,3*x.denominator,len(P)+d,P,d)
    assert not verify(x.numerator,x.denominator,len(P)+d-1,P,d)
    assert not verify(x.numerator+1,x.denominator,len(P)+d,P,d)
    k=x.denominator.bit_length()-1
    assert 0<=d and len(P)<=4*(2+2*k*(k+1)**2)
    V=[F(0)]
    for i,j in reversed(P):
        assert 0<=i<len(V) and 0<=j<len(V)
        a,b=V[i],V[j]
        assert abs(a-b)<1
        V.insert(0,(a+b+1)/2)
    assert V[0]+F(d,2)==x
    if x in best:
        assert len(P)+d==best[x],(x,P,d,best[x])
    else:
        print('10^100 +',x-large, 'core value',V[0],'gates',len(P),'total minus 2*10^100',len(P)+d-2*large)
        assert d>large
        if 2*x==int(2*x): assert len(P)+d==2*x
print(len(out),'tests passed, tamper tests on every accepted certificate')
