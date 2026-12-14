"""Finite audit of the state-count explanation using the Python scanner.
No calls to Lean and no reliance on the Lean implementation's cost annotations.
The local cost below is the predicted pre-compaction count. The independent
end-to-end test for actual Lean programs is in check_quadratic.py."""
from FusibleDigits import ZERO, integers, append
from explore_cost import costs

def links(a):
    n=0
    while a.state is not None:
        a=a.state
        n+=1
    return n

def walk_cost(a,j):
    rows=iso=gates=0
    while True:
        rows+=1
        s=a.state
        assert s is not None and a.shift<=a.last<j
        if s is ZERO:
            gates+=j
            break
        if s.state is not None:
            gates+=2+a.shift
            j-=a.shift
            a=s
            continue
        iso+=1
        gates+=j+2
        d=s.last
        while d and s.last==d:
            s=s.parent
            d-=1
        if not d:
            break
        a,j=s,d
    return rows,iso,gates

def audit(n,k):
    total=nested=peak=0
    def visit(a,count):
        nonlocal total,nested,peak
        if a.state is None:
            return
        before=links(a)
        for j in range(a.last+1,k+1):
            b=append(a,j)
            assert b is not None
            after=links(b)
            rows,iso,c=walk_cost(a,j)
            assert iso==costs(a,j)[0]
            assert iso+before<=1+after
            assert count+iso<=j+after-n<=j
            assert rows<=a.top
            assert c<=2*rows+j+j*iso
            assert c+j*before<=2*rows+j+j+j*after
            total+=1
            nested+=iso>=2
            peak=max(peak,iso)
            visit(b,count+iso)
    visit(integers(n),0)
    print('endpoint',n,'precision',k,'nonempty words',total,'nested last steps',nested,'peak carries in one step',peak)

for i in range(1,7):
    audit(i,14)
