"""Exact finite panel sanity checks of the rare-probability corollary.
These are tests, not the proof. All comparisons use rational arithmetic."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from random import Random
rng=Random(467)
checks=0
def above_triple(x):
    y=321*x-267
    return y>0 and y*y>16*102
for n in range(1,6):
 for trial in range(10):
  a=tuple(Q(rng.randrange(1,41),rng.randrange(1,12)) for _ in range(n))
  p=tuple(Q(rng.randrange(1,11),12000*n) for _ in a)
  u,v=sorted(Q(rng.randrange(0,51),rng.randrange(1,12)) for _ in range(2))
  assert sum(p)<=Q(1,1200)
  ids=tuple(range(n+2))
  def f(i,t):return a[i]+t if i<n else max(t,u if i==n else v)
  def g(i,t):return (1-p[i])*t+p[i]*max(a[i]/p[i],t) if i<n else max(t,u if i==n else v)
  def hidden(F):
   @lru_cache(None)
   def val(S):return sum(F(i,val(tuple(j for j in S if j!=i))) for i in S)/len(S) if S else Q(0)
   return val(ids)
  H,h=hidden(f),hidden(g)
  R=r=Q(0);count=0
  for order in permutations(ids):
   x=y=Q(0)
   for i in reversed(order):x,y=f(i,x),g(i,y)
   R+=x;r+=y;count+=1
  R/=count;r/=count;checks+=count
  e,D=sum(p),sum(x*y for x,y in zip(a,p))
  assert H/R>Q(4000,4173)
  assert h/r>Q(4000,4173)-e+D/(2*R)
  assert above_triple(h/r)
print('50 rare-probability panels; %d complete exact permutations; all strict margins passed'%checks)
