"""Exact independent check of bilinear grid interpolation and corner feasibility."""
from fractions import Fraction as F
from random import Random
rng=Random(471)
def A(k,x):
 return sum((k-j+1)*max(F(0),j-x) for j in range(k+1))
def B(k,x):
 return sum((m+1)*max(F(0),F(m,2)-x) for m in range(k+1))
def objective(k,r,U,D):
 return (1-r)*A(k,D)-B(k,D)-A(k,U)-r*(k+1)*(k+2)*(F(k,2)+U+D)
for _ in range(1600):
 k=rng.randrange(1,101);p=rng.randrange(k+3);q=rng.randrange(2*k+5)
 a=F(rng.randrange(101),100);b=F(rng.randrange(101),100);r=F(rng.randrange(-20,101),100)
 U=p+a;D=F(q,2)+b/2
 w=[(1-a)*(1-b),a*(1-b),(1-a)*b,a*b]
 Q=[objective(k,r,p,F(q,2)),objective(k,r,p+1,F(q,2)),
    objective(k,r,p,F(q+1,2)),objective(k,r,p+1,F(q+1,2))]
 assert objective(k,r,U,D)==sum(wi*qi for wi,qi in zip(w,Q))
 if objective(k,r,U,D)>=0:assert max(Q)>=0
for k in (200,201,500,1000,10000):
 for u in (F(818,1000),F(840,1000)):
  for d in (F(377,1000),F(399,1000)):
   for e in (-1,1):
    for f in (F(-1,2),F(1,2)):
     U=k*u+e;D=k*d+f
     assert U>=0 and D>=0 and U+D>=k and D<=U/2
print("1600 exact grid interpolation tests and 80 corner feasibility tests passed.")
