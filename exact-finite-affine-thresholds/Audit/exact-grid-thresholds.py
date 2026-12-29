"""Independent integer arithmetic audit of the exact threshold and signed root.
No floating point is used for the returned loss, tests or root sign."""
from fractions import Fraction as Q
import random
X=Q(171335645031,10**12); B=Q(387695027057,10**12)
def tri(n): return Q(n*(n+1),2)
def A(k,t):
 r=t.numerator//t.denominator;n=k-r;a=t-r
 return Q(n*(n+1)*(n+2),6)-a*Q(n*(n+1),2)
def Bsum(k,t):
 x=2*t;r=x.numerator//x.denominator;n=k-r;b=x-r
 return Q(n*(n+1)*(2*n+1),12)+(r+1-b)*Q(n*(n+1),4)-b*Q((r+1)*n,2)
def den(k,p,q):
 return (k+1)*(k+2)*(Q(k,2)+p+Q(q,2))+A(k,Q(q,2))
def loss(k,p,q):
 return (A(k,Q(q,2))-Bsum(k,Q(q,2))-A(k,Q(p)))/den(k,p,q)
def obj(k,p,q,r):
 return (1-r)*A(k,Q(q,2))-Bsum(k,Q(q,2))-A(k,Q(p))-r*(k+1)*(k+2)*(Q(k,2)+p+Q(q,2))
def gap(k,q,r):
 return ((Q(1,2)-r)*(k+1)*(k+2)-Q((q+1)*(q+2),2)-(1-r)*tri(k-q//2))/2
def low(k,p,r):return tri(k-p)-r*(k+1)*(k+2)
def argmax_by_step(lo,hi,step):
 # exact maximum at the first nonpositive increment, or right endpoint
 while lo<hi:
  mid=(lo+hi)//2
  if step(mid)>0:lo=mid+1
  else:hi=mid
 return lo
def rectmax(k,r):
 p=argmax_by_step(0,k,lambda p:low(k,p,r))
 q=argmax_by_step((3*k+3)//4,k,lambda q:gap(k,q,r))
 return obj(k,p,q,r),p,q
rng=random.Random(473)
for k in list(range(100,401))+[rng.randrange(1000,1000000) for _ in range(1000)]:
 p0=int(k*(1-X));q0=int(2*k*B)
 r,p,q=max((loss(k,p,q),p,q) for p in range(p0-4,p0+5) for q in range(q0-5,q0+6)
           if 0<=p<=k and 2*p+q>=2*k and q<=p)
 assert low(k,p,r)<=0<=low(k,p-1,r)
 assert gap(k,q,r)<=0<=gap(k,q-1,r)
 assert rectmax(k,r)[0]==0
 for s in (r-Q(1,10**12),r+Q(1,10**12),Q(0),Q(1)):
  v,pp,qq=rectmax(k,s)
  assert (v>0)==(s<r) and (v>=0)==(s<=r)
  if k<=400:
   assert obj(k,pp,qq,s)==max(obj(k,i,qq,s) for i in range(k+1))
   assert obj(k,pp,qq,s)==max(obj(k,pp,j,s) for j in range((3*k+3)//4,k+1))
print('1301 exact lattice threshold certificates, 5204 signed-root sign tests, 1204 brute axis checks per axis.')
