"""All rows retained, no random sampling. Integers for raw scores, floats for logs."""
import numpy as np
from math import gcd, isqrt, log, prod
from fractions import Fraction
from itertools import combinations

def tapes(X,N):
    Y=max(N+1,X); p=np.ones(Y+1,dtype=bool); p[:2]=False
    for i in range(2,isqrt(Y)+1):
        if p[i]:p[i*i::i]=False
    primes=np.flatnonzero(p)
    small=primes[primes<=isqrt(X)]
    big=primes[primes>isqrt(X)]
    raw=np.zeros(Y+1); U=np.zeros(Y+1)
    label=np.zeros(Y+1,dtype=np.int64)
    for v in small: raw[v::v]+=log(v)/log(X)
    for v in big:
        label[v::v]=v; U[v::v]+=log(v)/log(X)
    f=label==0;f[0]=False
    return f,raw,U,label,small

def trial(X,N,A,B,P,J):
    assert N<=B*X and len(set(p%A for p in P))==1 and min(P)>B and max(P)**2<=X
    assert all(all(p%k for k in range(2,isqrt(p)+1)) for p in P)
    f,small,U,L,pr=tapes(X,N)
    b=int(f[1:X+1].sum()); beta=1-b/X
    M=float(sum(Fraction(1,q) for q in P)); norm=M*M*X
    row=np.zeros(N+1,dtype=np.int64); D=0; short=0; full=0; W=0
    totals=np.zeros(9); bad_labels=0
    for q in P:
        y=X*f[q+1:N+2:q]-b
        row[1:len(y)+1]+=y
        D+=int(y@y)
    total=sum(int(v)**2 for v in row)
    for r,q in combinations(P,2):
        d=q-r; T=N//q
        t=np.arange(1,T+1,dtype=np.int64)
        m=q*t+1;n=r*t+1
        c=np.gcd(m,n); j=d//c
        assert np.all(c*j==d) and np.all(r*(m//c)+j==q*(n//c))
        assert np.all((L[m]==0)|(L[n]==0)|(L[m]!=L[n]))
        allowed=(j>J)
        y=(X*f[m]-b)*(X*f[n]-b)
        short+=2*int(y[~allowed].sum());full+=2*int(y[allowed].sum())
        # Lean ribbon readout for d=q-r omits primes dividing q*r*d.
        S=[v for v in pr if (q*r*d)%v]
        base=sum(log(v)/v for v in S)/log(X)
        def R(l):
            w=small[l].copy()
            for v in pr:
                if q*r*d%v==0: w[l%v==0]-=log(v)/log(X)
            return w-base
        g=R(m);h=R(n)
        # Check the exact signed per-residue upper and lower bounds.
        for z in range(d):
            ids=t%d==z
            bound=(3*log(4)**2*X+4*ids.sum()*(1+log(X)))/log(X)**2
            assert abs((g*h)[ids].sum())<=bound+1e-7
        # Scores for the copied-label control keep the true lag mask.
        u=U[m];v=U[n]; ctrl=U[t]-.5
        both=(~f[m])&(~f[n])
        raw=both.astype(float)-beta**2
        bridge=both.astype(float)-4*beta**2*u*v
        un=(u-.5)*(v-.5)
        adjustment=beta*(2*beta*(u+v) - ((1-f[m].astype(int))+(1-f[n].astype(int))))
        assert np.allclose(bridge+4*beta**2*un+adjustment,y.astype(float)/(X*X),atol=1e-12,rtol=0)
        # Separate jointly occupied labels by side of the pivot.
        pos=np.maximum(bridge,0)
        neg=np.minimum(bridge,0)
        W+=2*int(allowed.sum())
        for i,w in enumerate([g*h,un,ctrl**2,raw,bridge,pos,neg,abs(un),abs(y)/X**2]):
            totals[i]+=2*w[allowed].sum()/norm
        bad_labels+=int(((u>1.0000000001)|(v>1.0000000001))[allowed].sum())
    assert total==D+short+full
    assert abs(totals[4]-totals[5]-totals[6])<1e-8
    print(X,N,A,J,W,bad_labels,*(f'{v:.8f}' for v in [beta,full/(X*X*norm),*totals]),flush=True)
print('X N A J oriented_long mass_above_one beta actual lean_channel big_centered copy joint_excess pivot pos neg abs_big abs_actual')
for X in (1024,4096,16384,65536,262144,1048576):
    for J in (1,4,12):
        trial(X,X,2,1,[3,5,7,11,13,17,19,23,29,31],J)
    trial(X,2*X,3,2,[5,11,17,23,29],1)
    trial(X,X//3,3,2,[5,11,17,23,29],1)
