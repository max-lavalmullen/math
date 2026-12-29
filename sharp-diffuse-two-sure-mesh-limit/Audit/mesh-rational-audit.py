"""Exact independent finite-panel tests for uniform mesh convergence.
Sure-pair choices are in the rational main regime. This is a test, not a theorem proof."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import factorial
from random import Random
rng=Random(469)
count=0
for n in range(1,10):
 for trial in range(10):
  raw=[rng.randrange(0,30) for _ in range(n)]
  if not sum(raw):raw[0]=1
  a=tuple(Q(k,sum(raw)) for k in raw)
  e=max(a)
  # Main region: x>=0, x<=d, 2d+x<=1.
  x=Q(rng.randrange(0,21),100)
  d=x+(Q(1)-3*x)*Q(rng.randrange(0,101),200)
  u=1-x;v=u+d
  assert 0<=u<=1<=v and d<=u/2
  ids=tuple(range(n+2))
  def F(i,t):return a[i]+t if i<n else max(t,u if i==n else v)
  @lru_cache(None)
  def h(S):return sum(F(i,h(tuple(j for j in S if j!=i))) for i in S)/len(S) if S else Q(0)
  H=h(ids)
  @lru_cache(None)
  def beta(i,j):return Q(factorial(i)*factorial(j),factorial(i+j+1))
  def subsets(S):
   for mask in range(1<<len(S)):yield tuple(S[i] for i in range(len(S)) if mask>>i&1)
  R=Q(1,3)
  for T in subsets(tuple(range(n))):
   r=sum((a[i] for i in T),Q(0));z=Q(0)
   for U in subsets(T):
    t=sum((a[i] for i in U),Q(0))
    z+=beta(len(U),len(T)-len(U))*(max(u,r+max(v-t,0))+max(v,r+max(u-t,0)))
   R+=beta(len(T)+1,n-len(T))*z
  Rinf=Q(1,2)+v+(1-d)**3/6
  Dinf=(3*d*d-5*d**3-x**3)/6
  Hinf=Rinf-Dinf
  assert (H-Hinf)**2<=e and (R-Rinf)**2<=e
  assert (H/R-Hinf/Rinf)**2<=4*e
  if n<=4:
   K=Q(0);k=0
   for order in permutations(ids):
    t=Q(0)
    for i in reversed(order):t=F(i,t)
    K+=t;k+=1
   assert R==K/k;count+=k
print('90 affine panels, including zero and repeated shifts;',count,'complete permutations; exact squared mesh bounds all passed')
