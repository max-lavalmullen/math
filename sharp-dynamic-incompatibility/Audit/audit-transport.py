from fractions import Fraction as F
from random import Random
from math import sqrt
r=Random(503)
def row(a,x,c,h,z):
 k=min(a,x)
 return max(0,k-z-c*(a+x),k-h*(x+z)-c*(a+x))
for trial in range(20000):
 n=r.randrange(2,15)
 A=[r.randrange(31) for _ in range(n)];X=[r.randrange(31) for _ in range(n)]
 if sum(A)+sum(X)==0:continue
 den=sum(A)+sum(X);a=[F(v,den) for v in A];x=[F(v,den) for v in X];z=[v*F(r.randrange(11),10) for v in a]
 c,h=F(r.randrange(101),100),F(r.randrange(101),100)
 k=list(map(min,a,x));q=sum(z);K=sum(k)
 if q>=K:
    p=[max(0,u-v) for u,v in zip(z,k)];t=(q-K)/sum(p) if sum(p) else 0
    w=[v+t*d for v,d in zip(k,p)]
 else:
    p=[max(0,v-u) for u,v in zip(z,k)];t=(K-q)/sum(p) if sum(p) else 0
    w=[v-t*d for v,d in zip(k,p)]
 assert all(0<=u<=v for u,v in zip(w,a)) and sum(w)==q
 assert sum(min(u,v) for u,v in zip(w,x))==min(q,K)
 for i in range(n):
    assert not w[i]<z[i] or x[i]<=w[i]
    assert not z[i]<w[i] or w[i]<=k[i]
 g=sum(row(a[i],x[i],c,h,w[i])-row(a[i],x[i],c,h,z[i]) for i in range(n))
 assert float(g)<=(3-2*sqrt(2))/8+1e-14
print('20,000 exact arbitrary finite first-signal transport tests passed')
