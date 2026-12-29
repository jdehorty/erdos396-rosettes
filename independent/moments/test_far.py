"""Finite consistency checks only. Counts are integers, log comparisons use floating point."""
from collections import defaultdict
from itertools import permutations
from math import fsum, gcd, isqrt, log, lcm, isclose

def primes_through(n):
    a=bytearray([1])*(n+1)
    for i in range(2,isqrt(n)+1):
        if a[i]:
            a[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if a[i]]

def direct(x,pool):
    tag=[0]*(x+2)
    for p in primes_through(x+1):
        if p*p>x:
            for m in range(p,x+2,p):
                assert tag[m]==0
                tag[m]=p
    u=[log(p)/log(x+1) if p else 0 for p in tag]
    beta=sum(p>0 for p in tag[1:x+1])/x
    rows=list(permutations(pool,2))
    total=sum(x//max(q,r) for q,r in rows)
    H=fsum(1/max(q,r) for q,r in rows)
    zz=[]
    for q,r in rows:
        seen=set()
        for t in range(1,1+x//max(q,r)):
            m,n=q*t+1,r*t+1
            p,s=tag[m],tag[n]
            if p and s:
                assert p!=s and (p,s) not in seen
                seen.add((p,s))
                if s<2*abs(p-s)*(1+log(x))**2:
                    zz.append(u[m]*u[n])
    raw=len(zz)-total*beta**2
    # Evaluate the equal-power formula via polynomial coefficients through degree eight.
    def squared(a):
        return [fsum(a[j]*a[k-j] for j in range(len(a)) if 0<=k-j<len(a))
                for k in range(2*len(a)-1)]
    a=[5/3,-8/3]
    for d in [2,4,8]:
        err=1/a[0]**2
        coeff=squared(a)
        estimate=fsum(-err*coeff[k]*(fsum(z**k for z in zz)-
            total*(fsum(z**k for z in u[1:x+1])/x)**2) for k in range(1,d+1))
        assert abs(raw-estimate)<=err*H*x+1e-7*x
        a=[2*v for v in coeff]
        a[0]-=1
    print('same-start count and equal powers passed',x,len(zz))

def joint_count(q,r,d,e,K):
    if gcd(d,e)>1:
        assert (q-r)%gcd(d,e)
        return 0
    a=(-pow(q,-1,d))%d
    b=(-pow(r,-1,e))%e
    t=(a+d*((b-a)*pow(d,-1,e)%e))%(d*e)
    return (K-t)//(d*e)+1 if t else K//(d*e)

def compare(x,q,r,y,j,k):
    K=x//max(q,r)
    primes=[p for p in primes_through(isqrt(x)) if p>y]
    light=[0.]*(x+2)
    for p in primes:
        for n in range(p,x+2,p):
            light[n]+=log(p)/log(4*x)
    def build(a):
        co={1:1.}
        for _ in range(a):
            out=defaultdict(float)
            for d,v in co.items():
                for p in primes:
                    if (m:=lcm(p,d))<=x+1:
                        out[m]+=v*log(p)/log(4*x)
            co=out
        return co
    lhs=fsum(light[q*t+1]**j*light[r*t+1]**k for t in range(1,K+1))
    emp=lambda a: fsum(v**a for v in light[1:x+1])/x
    delta=lhs-K*emp(j)*emp(k)
    short=long=share=0.
    right=build(k)
    for d,a in build(j).items():
        for e,b in right.items():
            n=joint_count(q,r,d,e,K)
            if x<=1000:
                assert n==sum((q*t+1)%d==0 and (r*t+1)%e==0 for t in range(1,K+1))
            v=a*b*(n-K*(x//d)*(x//e)/x**2)
            if gcd(d,e)>1: share+=v
            elif d*e>x: long+=v
            else: short+=v
    assert isclose(delta,short+long+share,abs_tol=1e-9)
    assert -K/y-1e-10<=share<=0
    assert abs(short)<=3*2**(j+k-1)*log(4)*x/log(4*x)
    if j+k<=2: assert long==0
    print('power split passed',x,j,k,'long nonzero',abs(long)>1e-12)

if __name__=='__main__':
    for x in [1024,16384,65536]:
        direct(x,[3,5,7,11,13])
    for x in [1000,4096,10000]:
        for j,k in [(1,1),(2,1),(1,2),(2,2),(3,1)]:
            compare(x,5,3,5,j,k)
    assert joint_count(5,3,91,11,200)==1
    assert [t for t in range(1,201) if (5*t+1)%91==(3*t+1)%11==0]==[18]
    assert all((5*t+1)%7 or (3*t+1)%7 for t in range(1,201))
    assert sum((5*t)%7==(3*t)%7==0 for t in range(1,201))==28
    print('1001 boundary and zero-offset control passed')
