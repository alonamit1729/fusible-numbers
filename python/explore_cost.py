"""Exact maxima over accepted binary deficit words. No claim about larger k."""
from FusibleDigits import integers, append, ZERO

def costs(a,j):
    isolated=weighted=active=0
    while True:
        s=a.state
        if s is None or s is ZERO:
            break
        b=j-a.shift
        if s.state is not None:
            a,j=s,b
        else:
            isolated+=1
            weighted+=b-1
            if b-1>s.last:
                active+=1
            h=s.last
            while h and s.last==h:
                h-=1
                s=s.parent
            if h==0:
                break
            a,j=s,h
    return isolated,weighted,active
def explore(n,k):
    maxima=[(0,())]*3
    def walk(a,word,totals):
        if a.state is None:
            return
        for j in range(a.last+1,k+1):
            b=append(a,j)
            w=word+(j,)
            new=tuple(x+y for x,y in zip(totals,costs(a,j)))
            for i,v in enumerate(new):
                if v>maxima[i][0]:
                    maxima[i]=(v,w)
            walk(b,w,new)
    walk(integers(n),(),(0,0,0))
    return maxima
if __name__=='__main__':
    for k in [8,12,16]:
        for n in range(2,8):
            print(k,n,explore(n,k),flush=True)
