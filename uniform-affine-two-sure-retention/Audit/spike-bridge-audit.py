"""Independent exact tests for the finite rare-spike bridge, including
cases where the threshold is above the spike. No small-p assumption."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from random import Random
rng=Random(463)
ncheck=0;direct=0
for n in range(1,7):
 for trial in range(20):
  a=tuple(Q(rng.randrange(0,20),rng.randrange(1,8)) for _ in range(n))
  p=tuple(Q(rng.randrange(1,21),20) for _ in range(n))
  u,v=sorted(Q(rng.randrange(0,30),rng.randrange(1,8)) for _ in range(2))
  s=sum(a);M=s+v;E=sum(p)
  if s==0:continue
  def F(i,t):
   return a[i]+t if i<n else max(t,u if i==n else v)
  def G(i,t):
   return (1-p[i])*t+p[i]*max(a[i]/p[i],t) if i<n else max(t,u if i==n else v)
  @lru_cache(None)
  def value(S,ref):
   if not S:return Q(0)
   f=F if ref else G
   return sum(f(i,value(tuple(j for j in S if j!=i),ref)) for i in S)/len(S)
  S=tuple(range(n+2));h=value(S,False);H=value(S,True)
  diag=sum(x*y for x,y in zip(a,p))
  pair=v*E+(s*E-diag)/2
  assert 0<=h<=H<=M and H-h<=pair<=M*E
  for i in range(n):
   for j in range(5):
    t=Q(rng.randrange(0,100),rng.randrange(1,8))
    assert 0<=G(i,t)<=F(i,t) and F(i,t)-G(i,t)<=p[i]*t
    ncheck+=1
  if n<=5:
   R=r=Q(0);count=0
   for order in permutations(S):
    x=y=Q(0)
    for i in reversed(order):x=F(i,x);y=G(i,y)
    assert 0<=y<=x<=M and x-y<=M*E
    R+=x;r+=y;count+=1
   R/=count;r/=count;direct+=count
   assert R>=s/2+v and r<=R and r>0
   assert H/R>Q(4000,4173)
   assert h/r>Q(4000,4173)-E+diag/(2*R)
print(ncheck,'stage checks;',direct,'exact revealed-order perturbation comparisons; all hidden checks passed')
