from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
import json
from pathlib import Path
def gauss(M,y):
 a=[[F(v) for v in row]+[F(z)] for row,z in zip(M,y)]
 for j in range(len(a)):
  k=next((k for k in range(j,len(a)) if a[k][j]),None)
  if k is None:return None
  a[k],a[j]=a[j],a[k];d=a[j][j];a[j]=[v/d for v in a[j]]
  for k in range(len(a)):
   if k!=j:
    d=a[k][j];a[k]=[u-d*v for u,v in zip(a[k],a[j])]
 return [row[-1] for row in a]
def features(x):a,b,c=x;return [1,a+b+c,a*a+b*b+c*c,a*b+b*c+c*a]
SHIFT=[F(-3,4),F(3,196),F(-18,49)]
special={2:[(0,0,1),(0,0,2),(1,1,1),(2,2,2)],3:[(0,0,2),(0,0,3),(1,1,1),(3,3,3)],5:[(0,0,4),(1,1,2),(2,2,2),(5,5,5)],6:[(0,0,4),(0,0,5),(2,2,2),(6,6,6)]}
out=[]
for L in range(2,72):
 r=L%3;m=L//3;j=int(F(6*L,7)+SHIFT[r]+F(1,2))
 if L in [8,29,50,71]:j+=1
 C,D=[((m-1,m,m),(m,m,m)),((m,m,m),(m+1,m,m)),((m+1,m,m),(m+1,m+1,m))][r]
 rows=special.get(L,[(j,0,0),(L,L,L),C,D])
 M=[features(x) for x in rows];y=[1,L,F(L*L+2*L,3),F(L*L,3)]
 W=gauss(list(map(list,zip(*M))),y);d=gauss(M,[i*j*k for i,j,k in rows])
 assert W is not None and min(W)>=0 and d is not None,L
 den=lcm(*(q.denominator for q in d));D=[int(q*den) for q in d]
 wden=lcm(*(q.denominator for q in W));w=[int(q*wden) for q in W]
 a,b,c,d=D
 def poly(i,j,k):return a+b*(i+j+k)+c*(i*i+j*j+k*k)+d*(i*j+j*k+k*i)-den*i*j*k
 # full exact sorted grid independent check
 assert min(poly(*v) for v in combinations_with_replacement(range(L+1),3))>=0,L
 reduced=d-2*c>0
 # small L where spread sign does not hold need brute checker
 out.append(dict(L=L,counts=rows,dual=[a,b,c,d,den],weights=w,mass=wden,reduced=reduced))
 print(L,'reduced',reduced,'value',F(2,3)+sum(v*i*j*k for v,(i,j,k) in zip(W,rows))/L**3,flush=True)
assert json.loads(Path(__file__).with_name('small_data.json').read_text()) == json.loads(json.dumps(out))
print('All 70 finite exact certificates match the published data.')
