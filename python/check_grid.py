"""Independent wire encoder, exact rational oracle and counter checks.
No search or membership routine is used. Newest gate comes first."""
from fractions import Fraction
from itertools import product
from subprocess import run
from certificate import verify

cases=[]
def bits(n):
    return max(1,abs(n).bit_length())

def cap(a,q):
    w=bits(a)+bits(q)
    return 4*(2+2*w*(w+1)**2)

def word(w,x):
    assert 0<=x<1<<w
    return f"{x:0{w}b}"[::-1]

def encode(a,q,b,P,d):
    width=bits(cap(a,q))
    return word(bits(b),d)+''.join(word(width,x) for pair in P for x in pair)

def add(a,q,b,P,d):
    L=encode(a,q,b,P,d)
    ok=verify(a,q,b,P,d)
    cases.append((a,q,b,L,ok))

def addresses(m):
    return product(*(product(range(i), repeat=2) for i in range(m,0,-1)))

# Enumerate all programs with in-range relative addresses through four
# gates. Invalid fusions include inputs exactly one apart.
for m in range(5):
    for P in addresses(m):
        V=[Fraction(0)]
        legal=True
        for i,j in reversed(P):
            x,y=V[i],V[j]
            legal &= abs(x-y)<1
            V.insert(0,(x+y+1)/2)
        d=(m*3+len(cases))%11
        x=V[0]+Fraction(d,2)
        a,q=3*x.numerator,3*x.denominator
        add(a,q,m+d,list(P),d)
        assert cases[-1][-1]==legal
        add(a+1,q,m+d,list(P),d)
        assert not cases[-1][-1]
        if m+d:
            add(a,q,m+d-1,list(P),d)
            assert not cases[-1][-1]

N=10**100
P=[(0,1),(0,1),(0,0),(0,0)]
add(8*N+5,8,2*N+2,P,2*N-2)
add(1,2,1,[(1,0)],0)
add(1,2,1,[(cap(1,2),0)],0)
add(1,2,1,[(0,0)],0)
add(-1,2,1,[(0,0)],0)
add(0,0,0,[],0)
add(0,1,0,[],0)
add(0,1,5,[],7)
add(1,1,3,[(0,2),(0,0),(0,0)],0)
# Truncate a good core or add a partial field.
s=encode(13,8,4,P,0)
for i in range(len(s)):
    cases.append((13,8,4,s[:i],False))
for i in range(1,2*bits(cap(13,8))):
    cases.append((13,8,4,s+'0'*i,False))
# Overlong stream. The same bounded prefix must have identical charges.
extra=1+2*bits(cap(0,1))*cap(0,1)+1
for n in [extra,extra+10000]:
    cases.append((0,1,0,'0'*n,False))
data=''.join(f"{a} {q} {b} {L or '-'}\n" for a,q,b,L,_ in cases)
out=run(['lake','env','lean','--run','CheckBits.lean'],input=data,text=True,capture_output=True)
assert out.returncode==0,(out.stderr,out.stdout[-400:])
lines=out.stdout.splitlines()
assert len(lines)==len(cases)
for line,(a,q,b,L,ok) in zip(lines,cases):
    val,m,reads,probes,cells=line.split()
    assert val==str(ok).lower(),(line,a,q,b,L[:100],ok)
    m,reads,probes,cells=map(int,(m,reads,probes,cells))
    M=cap(a,q)
    assert m<=M and reads<=bits(b)+2+M*(2*bits(M)+3) and probes<=m*(m+3)
    w=bits(a)+bits(q)
    assert cells<=(2*w+2)*w*(w+1)
assert lines[-1]==lines[-2]
print(len(cases),'tests passed,',sum(t[-1] for t in cases),'accepted')
print('Oversized inputs both returned',lines[-1])
