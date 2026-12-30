from fractions import Fraction as F
from random import Random
r=Random(498)
for _ in range(1000):
 n=r.randrange(1,100)
 v=sorted(F(r.randrange(101),100) for _ in range(n+1))
 d=[F(0)]+sorted(F(r.randrange(201),100) for _ in range(n))
 p=[v[0]]+[v[i]-v[i-1] for i in range(1,n+1)]+[1-v[-1]]
 z=lambda i,t: int(i<=min(t,n))
 tau=[i if i<=n and d[i]<=1 else 0 for i in range(n+2)]
 assert sum(p)==1 and min(p)>=0
 assert all(sum(w*z(i,t) for i,w in enumerate(p))==v[t] for t in range(n+1))
 actual=sum(w*(z(i,tau[i])-d[tau[i]]) for i,w in enumerate(p))
 bound=sum(max(0,1-d[i])*p[i] for i in range(n+1))
 assert actual==bound
 b=F(r.randrange(101),100)
 vv=[b+min(t,1-b) for t in d]
 assert max(a-c for a,c in zip(vv,d))==b
 pp=[vv[0]]+[vv[i]-vv[i-1] for i in range(1,n+1)]
 assert sum(max(0,1-d[i])*pp[i] for i in range(n+1))-b==sum(max(0,1-d[i])*(min(d[i],1-b)-min(d[i-1],1-b)) for i in range(1,n+1))
print('1000 exact rational mean profiles and fixed-baseline sharp witnesses passed')
