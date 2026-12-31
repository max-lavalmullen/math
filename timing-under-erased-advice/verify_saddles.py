from fractions import Fraction as F
from itertools import combinations
from math import comb
def S(n,r):return sum(r**j for j in range(n))
def exact(N,M,r,p):
 assert 1<=M<=N and r>=1 and 0<=p<=1
 e=1-p
 if M==1:
  q=[r**(N-1-k)/S(N,r) for k in range(N)];g=1/S(N,r)
  C={( (k,),k):r**k/S(N,r) for k in range(N)}
 elif p<=1/S(N-M+1,r) and p<1:
  # small reveal rate: full geometric adverse prior, earliest M-1 dates always present.
  g=(1+p*r**(N-M+1)*S(M-1,r))/S(N,r)
  q=[r**(N-1-k)/S(N,r)for k in range(N)]
  u=[(g-p)*r**k for k in range(M-1)]
  assert all(x>=0 for x in u)
  A=sum(u);assert A<=e
  tail=[]
  for k in range(M-1,N):tail.append(g+(r-1)*(A+sum(tail)))
  assert A+sum(tail)==1
  C={}
  for l,weight in enumerate(tail,M-1):
   book=tuple(range(M-1))+(l,);W=weight/(1-A)
   for j,x in enumerate(u):C[(book,j)]=W*x/e
   C[(book,l)]=W*(1-A/e)
 else:
  # high reveal rate: truncated geometric and marked max.
  d=max(d for d in range(N-M+1) if p*(M-1)*S(d,r)<=N-d)
  t=N-d;g=(p*(M-1)*r**d+1)/(t*r**d+S(d,r));z=t*g-p*(M-1)
  assert 0<=z<=g<=p,(N,M,r,p,d,z,g)
  q0=1/(t*r**d+S(d,r));q=[q0*r**min(d,N-1-k)for k in range(N)]
  W=[z]
  for i in range(d):W.append(g+(r-1)*sum(W))
  assert sum(W)==1
  C={}
  for T in combinations(range(t-1),M-1):
   book=T+(t-1,);C[(book,t-1)]=W[0]/comb(t-1,M-1)
  if d:
   f=(g-z)/(p*(1-z));assert 0<=f<=1
   for l,weight in enumerate(W[1:],t):
    for T in combinations(range(t-1),M-1):
     book=T+(l,);C[(book,l)]=weight*(1-f)/comb(t-1,M-1)
    for T in combinations(range(t-1),M-2):
     book=T+(t-1,l);C[(book,l)]=weight*f/comb(t-1,M-2)
 assert sum(q)==1 and sum(C.values())==1 and all(x>=0 for x in C.values())
 def loss(j,k):return r if j<k else int(j>k)
 def cost(book,j,k):return p*min(loss(l,k)for l in book)+e*loss(j,k)
 for s in combinations(range(N),M):
  for j in s:assert sum(q[k]*cost(s,j,k)for k in range(N))>=1-g,(N,M,r,p,s,j)
 for k in range(N):assert sum(v*cost(s,j,k)for (s,j),v in C.items())==1-g,(N,M,r,p,k,g)
 return g
if __name__=='__main__':
 n=0
 for N in range(1,10):
  for M in range(1,N+1):
   for r in (F(1),F(5,4),F(2),F(4)):
    for p in [F(i,10)for i in range(11)]+[1/S(N-M+1,r)]:
     exact(N,M,r,p);n+=1
 print('verified exact rational saddle pairs',n)

# Independently enumerate ordered nonnegative cell-size compositions.
# The overload inequality gives the exact best guarantee for a fixed
# partition in the symmetric private case.
def compositions(n,m):
 if m==1:
  yield (n,)
 else:
  for s in range(n+1):
   for tail in compositions(n-s,m-1):yield (s,)+tail

def partition_gain(s,p):
 # For every nonempty subset J, g*sum_J s <= p*|J| + (1-p).
 n=len(s)
 return min((p*len(j)+1-p)/sum(s[k]for k in j)
  for l in range(1,n+1) for j in combinations(range(n),l)
  if sum(s[k]for k in j)>0)

def check_private():
 count=0
 for N in range(1,8):
  for M in range(1,N+1):
   q,rho=divmod(N,M)
   # Empty cells allowed but never improve the worst type.
   parts=list(compositions(N,M))
   for p in (F(0),F(1,7),F(1,2),F(4,5),F(1)):
    g=(p*M+1-p)/N
    if rho:g=min(g,(p+(1-p)/rho)/(q+1))
    assert max(partition_gain(s,p)for s in parts)==g
    count+=1
 print('verified exact private partition optima',count)

if __name__=='__main__':check_private()
