"""Exact checks of the single-seat identity, plus a deterministic control."""
from fractions import Fraction as F
from math import isqrt

def primes_through(x):
    isprime=bytearray([1])*(x+1)
    isprime[:2]=b'\x00\x00'
    for p in range(2,isqrt(x)+1):
        if isprime[p]:
            isprime[p*p::p]=bytes((x-p*p)//p+1)
    return [i for i in range(isqrt(x)+1,x+1) if isprime[i]]

def test(x,slow):
    ps=primes_through(x)
    tag=[0]*(x+1)
    for p in ps:
        for m in range(p,x+1,p):
            assert not tag[m]
            tag[m]=p
    occupied=[(tag[m],tag[m+1]) for m in range(1,x) if tag[m] and tag[m+1]]
    assert len(set(occupied))==len(occupied)
    if slow:
        copies=[(p,q) for p in ps for q in ps if
                any(n%p==0 and (n+1)%q==0 for n in range(1,x))]
        assert sorted(copies)==sorted(occupied)
    B=sum(x//p for p in ps)
    assert B==sum(map(bool,tag))
    both=sum(not tag[n] and not tag[n+1] for n in range(1,x))
    rho=F(x-B,x)
    err=both-(x-1)*rho*rho
    residual=len(occupied)-F(B*B,x)
    assert err==residual+bool(tag[x])-1+rho*rho
    return B,len(occupied),both,rho,err
for x in range(1,151): test(x,True)
print('All X=1..150 passed direct prime-pair enumeration and the exact identity.')
for x in (100,1000,10000,100000,1000000):
    b,c,a,r,e=test(x,False)
    print(f'X={x} B={b} pairs={c} smooth-pairs={a} rho={r} signed-error={e} normalized={float(e/x):+.8f}')
print('Control: paired signs, unrelated to smoothness')
P=[1]; Q=[1]
for k in range(1,17):
    P,Q=P+Q,P+[-x for x in Q]
    dup=[a for x in P for a in [x,x]]
    lag=sum(a*b for a,b in zip(dup,dup[1:]))
    assert abs(lag-len(P))==1
    if k in (2,4,8,12,16): print('length',len(dup),'lag / length',F(lag,len(dup)))
