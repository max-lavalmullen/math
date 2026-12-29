import json
from fractions import Fraction as F
from pathlib import Path
C=json.load((Path(__file__).parent/'strong-monotone-envelope.json').open())
D=json.load((Path(__file__).parent/'strong-monotone-line-duals.json').open())
assert len(C['leaves'])==len(D)
n=0
for leaf,rows in zip(C['leaves'],D):
 a,b,c,d=map(F,leaf['box']);d0=b;v0=d
 pts=[tuple(map(F,p)) for p in leaf['hull']]
 assert len(rows)==len(pts)-1
 for pair,row in zip(zip(pts,pts[1:]),rows):
  (x,y),(z,t)=pair;k,q=map(F,row['line'])
  assert k*x+q==y and k*z+q==t and q>=0 and k+q>=0
  for lo,hi,tag,dual in [(F(0),min(F(1),2*d0),0,row['duals'][0]),(max(F(0),2*d0),F(1),1,row['duals'][1])]:
   if lo>hi:assert dual is None;continue
   def part(i,r):
    return [d0,r-a,2*v0-2*r,v0+d0-3*r/2 if tag==0 else v0-r][i]
   i,j,w=dual;w=F(w);assert 0<=w<=1
   for r in (lo,hi):assert w*part(i,r)+(1-w)*part(j,r)<=k*r+q,(leaf,row,r);n+=1
print(n,'independent exact endpoint dual identities all passed')
