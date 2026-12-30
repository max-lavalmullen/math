import random,itertools
from fractions import Fraction as F
from scipy.optimize import linprog
def cell(a,b,z,c):
 return [a,b,a-c*(a+b),b-c*(a+b),a+z-c*(a+b),b-z-c*(a+b)]
def solve(p,a,b,s,t,c):
 L=max(0,b+t-(1-p))-min(a,s)
 U=min(b,t)-max(0,a+s-p)
 k=t-s
 def pay(z):
  return [x+y for x,y in itertools.product(cell(p-a,1-p-b,k-z,c),cell(a,b,z,c))]
 x,y=pay(L),pay(U)
 v=max(map(min,zip(x,y)))
 # LP independently randomizes complete deterministic contingent policies
 lp=linprog([0]*36+[-1],A_ub=[[-float(w) for w in x]+[1],[-float(w) for w in y]+[1]],b_ub=[0,0],A_eq=[[1]*36+[0]],b_eq=[1],bounds=[(0,None)]*36+[(None,None)],method="highs")
 assert lp.success and abs(-lp.fun-float(v))<1e-8
 def interval(a,b):return(min(0,b-a)-c*(a+b),max(0,b-a)+c*(a+b))
 l,u=interval(p-a,1-p-b);l0,u0=k-u,k-l
 l1,u1=interval(a,b)
 base=max(p-a,1-p-b)+max(a,b)
 zval=base+max(0,l0-u1,l1-u0,l0-U,l1-U,l0+l1-2*U,L-u0,L-u1,2*L-u0-u1)
 assert zval==v
 vY=max(p-s,1-p-t)+max(s,t)
 bench=max(base,vY-c)
 return v,bench,(L,U,l0,u0,l1,u1),[(i//6,i%6) for i,(a,b) in enumerate(zip(x,y)) if min(a,b)==v]
rand=random.Random(492)
for _ in range(300):
 p=F(rand.randint(1,19),20)
 a,s=(p*F(rand.randint(0,20),20) for i in range(2))
 b,t=((1-p)*F(rand.randint(0,20),20) for i in range(2))
 c=F(rand.randint(0,20),20)
 v,bench,*_=solve(p,a,b,s,t,c)
 assert v>=bench
 assert solve(p,a,b,s,t,0)[0]==max(max(p-a,1-p-b)+max(a,b),max(p-s,1-p-t)+max(s,t))
print("300 exact randomized LP comparisons, and zero cost best-source check passed")
print(solve(F(1,2),F(1,40),F(9,40),F(1,40),F(19,40),F(1,4)))
