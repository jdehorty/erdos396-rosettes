"""Fixed-offset checks. Only integer arithmetic and exact fractions enter assertions."""
from fractions import Fraction as F
from math import isqrt, gcd, prod
from itertools import permutations

def large_prime_tags(X):
    n=X+1
    sieve=bytearray([1])*(n+1)
    sieve[0:2]=bytes(2)
    for d in range(2,isqrt(n)+1):
        if sieve[d]: sieve[d*d::d]=bytes((n-d*d)//d+1)
    primes=[p for p in range(isqrt(X)+1,n+1) if sieve[p]]
    tags=[0]*(n+1)
    for p in primes:
        for t in range(p,n+1,p):
            assert not tags[t]
            tags[t]=p
    assert sum(X//p for p in primes)==sum(x!=0 for x in tags[1:X+1])
    return primes,tags

def independently_occupied(X,q,r,primes):
    # The first start is a nonzero residue on each forbidden circle.
    T=X//max(q,r)
    pairs=set()
    for p in primes:
        for s in primes:
            if s==p: continue
            a=(-pow(q,-1,p))%p
            b=(-pow(r,-1,s))%s
            first=a+p*((b-a)*pow(p,-1,s)%s)
            if 1<=first<=T: pairs.add((p,s))
    return pairs

def check(X,P,full):
    assert max(P)**2<=X
    primes,tag=large_prime_tags(X)
    B=sum(X//p for p in primes)
    beta=X-B
    M=sum(F(1,q) for q in P)
    scale=M*M*X
    def score(m): return X*(tag[m]==0)-beta
    fan=[0]*(X+1)
    diag=0
    for q in P:
        for t in range(1,X//q+1):
            z=score(q*t+1)
            diag+=z*z
            fan[t]+=z
    power=sum(y*y for y in fan)
    assert F(diag,X**2)<=M*X
    raw=correction=hits=near=0
    J=X//(X.bit_length()**2)  # integer test width, separate from the natural-log width
    for q,r in permutations(P,2):
        T=X//max(q,r)
        pairs=set(); keys=set()
        mu=mv=cov=0
        for t in range(1,T+1):
            u,v=q*t+1,r*t+1
            p,s=tag[u],tag[v]
            x,y=score(u),score(v)
            mu+=x; mv+=y; cov+=x*y
            if p and s:
                assert p!=s and p*s>X and (p,s) not in pairs
                pairs.add((p,s))
                b=v//s
                d=s-p
                assert (q*b*d+r-q)%p==0 and q*b*d+r-q!=0
                assert p*s<=max(q,r)*(abs(d)+1)*(X+1)
                if b*abs(d)<=J and 2*q*J+q+r<=X:
                    assert (b,d) not in keys
                    keys.add((b,d))
            if q>r and full:
                c=gcd(u,v); j=(q-r)//c
                assert j>0 and c*j==q-r
                left=r*(u//c); right=q*(v//c)
                assert right==left+j
                for m,z in [(u,left),(v,right)]:
                    assert tag[m]==next((p for p in primes if z%p==0),0)
        if full: assert pairs==independently_occupied(X,q,r,primes)
        delta=len(pairs)*X**2-T*B**2
        assert cov==delta+B*(mu+mv)
        raw+=delta; correction+=B*(mu+mv)
        hits+=len(pairs); near+=len(keys)
        if full: assert len(keys)<=sum(2*(J//b)+1 for b in range(1,J+1))
    assert power==diag+raw+correction
    return hits,near,*(F(x,X**2)/scale for x in (power,diag,raw,correction))

P=(3,5,7)
for X in range(49,181): check(X,P,True)
print('132 scales X=49..180, six ordered slope pairs each, CRT versus direct checks passed.')
P=(3,5,7,11,13)
print('Fixed pool',P,'L=2 N=X. J=floor(X / bit_length(X)^2).')
print('X, occupied, b*gap<=J, energy, diagonal, raw, correction (last four normalized by M^2 X)')
for X in (1024,16384,262144,1048576):
    h,n,*vals=check(X,P,False)
    print(X,h,n,*(f'{float(x):+.9f}' for x in vals))
# Exact external-to-the-size-bound control, found by a larger scan.
X,q,r=1500,19,5
_,tags=large_prime_tags(X)
codes=[]
for t in (69,77):
    assert t <= X//max(q,r)
    p,s=tags[q*t+1],tags[r*t+1]
    b=(r*t+1)//s
    codes.append((b,s-p))
    assert 2*q*b*abs(s-p)+q+r>X
    assert (q*b*(s-p)+r-q)%p==0
    print('Outside the size bound: X q r t p s key',X,q,r,t,p,s,codes[-1])
assert codes==[(2,132),(2,132)]
