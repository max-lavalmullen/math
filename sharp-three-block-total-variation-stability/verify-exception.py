"""Verify every exceptional L=12 stability certificate using only Python fractions."""
import itertools,json
from pathlib import Path
from fractions import Fraction as F
D=json.loads(Path(__file__).with_name('exception-stability-pairs.json').read_text())
L=12;a,b,c,d,e=1440,-304,16,42,9
roots=[(0,0,9),(0,0,10),(4,4,4),(3,4,4),(12,12,12)]
lo=[F(8,81),F(0),F(8,9),F(0),F(1,81)]
hi=[F(0),F(12,153),F(115,153),F(24,153),F(2,153)]
dlt=[y-x for x,y in zip(lo,hi)]
dot=lambda x,y:sum(a*b for a,b in zip(x,y))
signs=list(itertools.product([F(-1),F(1)],repeat=5));required=set(signs)
for f in signs:
 for g in signs:
  sf=dot(f,dlt);sg=dot(g,dlt)
  if sf>0 and sg<0:required.add(tuple((-sg*x+sf*y)/(sf-sg) for x,y in zip(f,g)))
vs=list(itertools.combinations_with_replacement(range(L+1),3))
def feat(v):
 i,j,k=v;S=i+j+k;D=i*i+j*j+k*k;C=i*j+j*k+k*i
 return [1,S,D,C]
def residual(v):
 i,j,k=v;_,S,D,C=feat(v);return a+b*S+c*D+d*C-e*i*j*k
K=F(D['best']['K']);found=set();maxK=F(0)
for row in D['vertices']:
 f=tuple(F(x) for x in row['f']);z=[F(x) for x in row['dual']];found.add(f)
 best=max(dot(f,lo),dot(f,hi))
 assert -(z[0]+L*z[1]+56*z[2]+48*z[3])>=-best/2
 for v in vs:
  rhs=(f[roots.index(v)] if v in roots else 1)/2
  assert dot(z,feat(v)+[residual(v)])>=rhs,(f,v)
 assert z[-1]*e*L**3<=K
 maxK=max(maxK,z[-1]*e*L**3)
assert found==required and maxK==K==F(29744,7)
# Exact primal witness and dual functional independent of numerical LP.
p={tuple(v):F(w) for v,w in D['best']['p']};assert all(w>=0 for w in p.values())
assert [sum(p[v]*feat(v)[i] for v in p) for i in range(4)]==[1,L,56,48]
gap=sum(w*residual(v) for v,w in p.items())/F(e*L**3)
f=tuple(F(x) for x in D['best']['f']);assert dot(f,dlt)==0 and all(abs(x)<=1 for x in f)
obj=(sum(p.get(v,0)*f[i] for i,v in enumerate(roots))+sum(w for v,w in p.items() if v not in roots)-dot(f,lo))/2
assert obj==K*gap==F(208,1701)
t=F(43,3402);assert F(1,81)<=t<=F(2,153)
weights=[F(16,9)-136*t,108*t-F(4,3),F(29,9)-189*t,216*t-F(8,3),t]
distance=(sum(abs(p.get(v,0)-w) for v,w in zip(roots,weights))+sum(w for v,w in p.items() if v not in roots))/2
assert distance==obj
print(len(required),'dual certificates,',len(vs),'sorted triples; sharp K12 =',K,'gap',gap,'TV',distance)
