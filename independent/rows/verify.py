from math import isqrt,gcd,prod,log
from fractions import Fraction as F
from itertools import combinations
def primes(n):
 s=bytearray([1])*(n+1)
 s[0:2]=b'\0\0'
 for p in range(2,isqrt(n)+1):
  if s[p]:s[p*p::p]=bytes(len(s[p*p::p]))
 return [j for j in range(n+1) if s[j]]
n=500
ps=primes(n)
phi=[sum(gcd(i,d)==1 for i in range(1,d+1)) for d in range(n+1)]
N=0
for L in [2,3,4]:
 for K in range(2,11):
  X=K**L
  f=[int(m>0 and all(m%p for p in ps if p**L>X)) for m in range(n+1)]
  z=[F(0)]+[F(sum(phi[d]*f[d] for d in range(1,m+1) if not m%d),m) for m in range(1,n+1)]
  for m in range(1,n+1):
   assert z[m]==F(prod(p**sum(m%p**a==0 for a in range(1,10)) for p in ps if p**L<=X and not m%p),m)
   for S in [[],[0],[1],[0,1,2],[0,1,2,3,4]]:
    if m+max(S,default=0)>n:continue
    assert 0<=prod(z[m+i] for i in S)-prod(f[m+i] for i in S)<=F(1,K)
    N+=1
print('totient and product checks:',N)
for X in [10000,100000,1000000]:
 ps=primes(X+2)
 a=bytearray([1])*(X+3)
 for p in ps:
  if p*p>X:a[p::p]=bytes((X+2)//p)
 R=sum(a[1:X+1])
 for S in [(1,),(1,2),(0,)]:
  g=[prod(a[m+i] for i in S)*X**len(S)-R**len(S) for m in range(X+1)]
  Q=[p for p in ps if 100<=p<200]
  Z=X**(2*len(S))
  def pair(q,r):return sum(g[q*t]*g[r*t] for t in range(1,X//max(q,r)+1))
  C=[F(pair(q,r)*max(q,r),X*Z) for q,r in combinations(Q,2) if r-q<=log(q)**2]
  E=sum(pair(q,r) for q in Q for r in Q)
  D=sum(abs(sum(g[q*t] for q in Q if q*t<=X)) for t in range(1,X//100+1))
  assert 100*D**2<=X*E
  print('X',X,'offsets',S,'pairs',len(C),'signed mean %.6f max %.6f'%(sum(C)/len(C),max(C)))
