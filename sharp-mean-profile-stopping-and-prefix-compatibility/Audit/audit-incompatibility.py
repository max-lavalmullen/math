from fractions import Fraction as F
from itertools import product
import ast,re
import json
from pathlib import Path
certificates=json.loads(Path(__file__).with_name('incompatibility-certificates.json').read_text())
m=[[F(6,10),F(6,10),F(2,10)],[F(6,10),F(2,10),F(6,10)],[F(2,10),F(5,10),F(4,10)],[F(6,10),F(7,10),F(5,10)]]
paths=list(product(range(2),repeat=3));nodes=[(i,h) for i in range(1,4) for h in product(range(2),repeat=i)]
# 32 state-path masses, 14 epigraph variables
N=46;eq=[];rhs=[];ub=[]
for s in range(4):
    v=[F(0)]*N
    for j in range(8):v[s*8+j]=1
    eq.append(v);rhs.append(F(1,4))
    for t in range(3):
        v=[F(0)]*N
        for j,h in enumerate(paths):
            if h[t]:v[s*8+j]=1
        eq.append(v);rhs.append(m[s][t]/4)
for k,(i,h) in enumerate(nodes):
    for s in range(4):
        v=[F(0)]*N
        for j,p in enumerate(paths):
            if p[:i]==h:v[s*8+j]=1
        v[32+k]=-1;ub.append(v)
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
out=[]
for cert,target in zip(certificates,[F(3,8),F(23,60),F(23,30)]):
    w=cert['weights']; val=cert['value']
    p,e,u=(list(map(F,cert[k])) for k in ('primal','eqdual','ubdual'))
    c=[F(0)]*32+[F(w[i-1]) for i,_ in nodes]
    assert len(p)==46 and len(e)==16 and len(u)==56
    assert all(x>=0 for x in p) and all(dot(row,p)==r for row,r in zip(eq,rhs)) and all(dot(row,p)<=0 for row in ub)
    assert all(x<=0 for x in u)
    assert all(sum(e[i]*row[k] for i,row in enumerate(eq))+sum(u[i]*row[k] for i,row in enumerate(ub))<=c[k] for k in range(N))
    assert dot(c,p)==dot(e,rhs)==target==F(val)
    out.append(dict(weights=w,value=str(target),primal=list(map(str,p)),eqdual=list(map(str,e)),ubdual=list(map(str,u))))
assert F(23,30)-F(3,8)-F(23,60)==F(1,120)
import json
assert out==certificates
print('All three primal and dual exact certificates passed; strict simultaneous minimizer incompatibility gap 1/120.')
