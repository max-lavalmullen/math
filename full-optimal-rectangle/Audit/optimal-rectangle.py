"""Exact rational auditing of interpolation and optimal-cell geometry.
The theorem rests on symbolic proofs, not the finite instances here."""
from fractions import Fraction as Q
import random
from pathlib import Path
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

rng=random.Random(477)
ks=list(range(100,401))+[rng.randrange(1000,10**7) for _ in range(1000)]
checks=0; ties={1:0,2:0,4:0}
for k in ks:
    p0=round(.828664354969*k);q0=round(.775390054113*k)
    r,p,q=max((loss(k,p,q),p,q) for p in range(p0-3,p0+4) for q in range(q0-4,q0+5))
    assert rectmax(k,r)[0]==0
    winners={(i,j) for i in range(p-2,p+3) for j in range(q-2,q+3) if obj(k,i,j,r)==0}
    pp={i for i,j in winners};qq={j for i,j in winners}
    assert winners=={(i,j) for i in pp for j in qq}
    assert max(pp)-min(pp)<=1 and max(qq)-min(qq)<=1
    ties[len(winners)]+=1
    for _ in range(8):
        i=p+rng.randrange(-2,3);j=q+rng.randrange(-2,3)
        a=Q(rng.randrange(0,17),16);b=Q(rng.randrange(0,17),16)
        z00=obj(k,i,j,r);z10=obj(k,i+1,j,r);z01=obj(k,i,j+1,r);z11=obj(k,i+1,j+1,r)
        # obj expects p and twice the gap; it also works at fractional indices.
        z=obj(k,i+a,j+b,r)
        assert z==(1-a)*(1-b)*z00+a*(1-b)*z10+(1-a)*b*z01+a*b*z11
        assert all(x<=0 for x in (z00,z10,z01,z11))
        assert (z==0)==(min((1-a)*(1-b)*z00,a*(1-b)*z10,(1-a)*b*z01,a*b*z11)==0)
        expected=min(pp)<=i+a<=max(pp) and min(qq)<=j+b<=max(qq)
        assert (z==0)==expected
        checks+=1
print('Exact horizons',len(ks),'grid winner counts',ties,'exact rational cell checks',checks)
