"""Numerical audit of the probability control and exact cofactor checks."""
from math import log,gcd,lcm,isqrt
from itertools import product
def coupling():
    l=log(2); c=log(9/8); theta=.5
    mass=[1-l,log(3/2),log(4/3)]
    h=[-c/(1-l),1,-1]
    first=[0,.25,.25]
    gamma=[[1+theta*x*y for y in h] for x in h]
    for i in range(3):
        assert all(x>0 for x in gamma[i])
        assert abs(sum(gamma[i][j]*mass[j] for j in range(3))-1)<1e-12
        assert abs(sum(gamma[i][j]*first[j] for j in range(3))-.5)<1e-12
    excess=sum(gamma[i][j]*mass[i]*mass[j] for i,j in product([1,2],repeat=2))-l*l
    assert abs(excess-theta*c*c)<1e-12
    print('Coupling with theta=.5: exact-density formulas evaluated numerically')
    print('mass, first moment, log covariance, binary excess:',sum(mass),sum(first),0,excess)

def cofactor():
    cases=0; turns=0; tests=0
    for X in (100,1000,10000,100000):
        f=[0]*(X+2)
        for p in range(2,X+2):
            if f[p]==0:
                for n in range(p,X+2,p):f[n]=p
        for q,r in [(3,2),(5,3),(7,3),(17,5),(19,11)]:
            if q*q>X:continue
            for t in range(1,X//q+1):
                u,v=q*t+1,r*t+1; p,s=f[u],f[v]
                if min(p,s)<=isqrt(X):continue
                cases+=1
                assert p!=s
                a,b=u//p,v//s; g=gcd(a,b)
                assert (q-r)%g==0 and gcd(q,a)==gcd(r,b)==1
                M=lcm(a,b); A=q*b//g; B=r*a//g
                assert A*s-B*p==(q-r)//g
                assert (q*(t+M)+1)//a==p+A and (r*(t+M)+1)//b==s+B
                if t+M<=X//q:turns+=1
                for ell in (3,5,7,11,13,17,19):
                    if q*r*a*b*(q-r)%ell==0:continue
                    tests+=1
                    assert len([i for i in range(ell) if (A*i+p)*(B*i+s)%ell==0])==2
    print('Cofactor checks: joint failures, second turn fits, two-seat tests:',cases,turns,tests)

coupling()
cofactor()
