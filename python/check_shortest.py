"""Independent breadth-first enumeration of exact registers, without
the Lean sort restriction. Check completeness, minimality and witnesses."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import ast, subprocess

depth = 7
states = {frozenset({F(0)})}
best = {F(0): 0}
zig = [F(0), F(1,2)]
for m in range(1, depth+1):
    new = set()
    for s in states:
        for a,b in combinations_with_replacement(s,2):
            if abs(a-b) >= 1: continue
            x = (a+b+1)/2
            if x in s: continue
            new.add(s | {x})
            best.setdefault(x,m)
    states = new
    if m>1: zig.append((zig[-1]+zig[-2]+1)/2)
    for k in range(2,m+1):
        assert max(y for y in best if y.denominator >= 2**k)==zig[k]+F(m-k,2)
    print(m,len(states),len(best),'states and distinct outputs through this depth')
queries = [(x,'-',n) for x,n in best.items()]
queries.extend((x,str(n-1),None) for x,n in best.items() if n>0)
queries.extend((x,'-',None) for x in [F(-1),F(1,3),F(17,16),F(9,16),F(1,4)])
queries.extend([(F(200),'-',400),(F(49,32),'-',5)])
inputs = ''.join(f'{x.numerator} {x.denominator} {b}\n' for x,b,_ in queries)
p = subprocess.run(['lake','env','lean','--run','ShortestExamples.lean'],
                   input=inputs,text=True,stdout=subprocess.PIPE,check=True)
lines = p.stdout.splitlines()
assert len(lines)==len(queries), (lines[:3],len(lines),len(queries))
for (x,b,n),line in zip(queries,lines):
    if n is None:
        assert line=='none',(x,line)
        continue
    P = ast.literal_eval(line)
    assert len(P)==n,(x,n,P)
    V = [F(0)]
    for i,j in reversed(P):
        assert 0<=i<len(V) and 0<=j<len(V)
        u,v=V[i],V[j]
        assert abs(u-v)<1
        z=(u+v+1)/2
        assert V[0]<z<=x
        V.insert(0,z)
    assert V[0]==x
print(len(lines),'exact tests passed, including every minimum through depth',depth)
