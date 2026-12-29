from fractions import Fraction as F
import itertools,json
from pathlib import Path
root=Path(__file__).resolve().parent
d=json.load(open(root/'w447-all-cell-uniform-centers.json'))
grid=list(itertools.combinations_with_replacement(range(4),3));P=[(1,a+b+c,a*a+b*b+c*c,a*b+a*c+b*c,a*b*c) for a,b,c in grid]
def rank(M):
 M=[list(map(F,row)) for row in M];k=0
 for j in range(len(M[0])):
  i=next((i for i in range(k,len(M)) if M[i][j]),None)
  if i is None:continue
  M[k],M[i]=M[i],M[k];t=M[k][j];M[k]=[x/t for x in M[k]]
  for i in range(len(M)):
   if i!=k and M[i][j]:
    t=M[i][j];M[i]=[x-t*y for x,y in zip(M[i],M[k])]
  k+=1
 return k
n=0;slacks=0;maxes=[];lims=[]
for c in d:
 S=c['S'];prev=None;ends=[]
 for p in c['pieces']:
  l,h,a,b=map(F,[p['lo'],p['hi'],p['slope'],p['intercept']])
  Y=list(map(F,p['dual']));Z=[sum(x*y for x,y in zip(Y,P[i])) for i in S]
  assert all(z>=0 for z in Z) and sum(Z)==1
  assert [i for i,z in zip(S,Z) if z==0]==p['tight']
  assert Y[4]==a and sum(x*y for x,y in zip(Y,[1,3,5,3,F(1,3)]))==b
  assert len(p['geometry'])==1
  W=p['geometry'][0]['witness'];U=W['sub']
  A,B=map(lambda k:list(map(F,W[k])),['slope','intercept'])
  assert A[-1]==a and B[-1]==b
  rankU=rank([P[i] for i in p['tight']])
  assert len(p['tight'])-rankU==(1 if n==0 else 0)
  vectors=[]
  for g in [l,h]:
   r=a*g+b; v=[F(0)]*20
   for i in S:v[i]=r
   for j,i in enumerate(U):v[i]+=A[j]*g+B[j]
   assert r>=0 and all(v[i]>=r for i in S)
   assert all(v[i]==r for i in S if i not in p['tight'])
   assert tuple(sum(v[i]*P[i][j] for i in range(20)) for j in range(5))==(1,3,5,3,F(1,3)+g)
   ends.append((g,r));vectors.append(v)
  if prev:
   assert prev[0]==l and prev[1]==a*l+b
   # At first tie the low-G family has collapsed; matching optimum center.
   assert prev[2]==vectors[0]
  prev=(h,a*h+b,vectors[-1]);n+=1;slacks+=len(S)
 maxes.append(max(ends,key=lambda e:e[1]));lims.append((ends[0],ends[-1]))
print('exact pieces',n,'dual coordinate tests',slacks,'basis systems',sum(c['checked'] for c in d),'endpoint witness checks',2*n)
print('maxima',maxes)
print('unique global max',max(maxes,key=lambda e:e[1]))
print('open-cell continuation limits:')
for i,ab in enumerate(lims):print(i,*ab)
assert max(maxes,key=lambda e:e[1])==(F(8,21),F(1,7))

# Independent fixed-target certificates, support-specific rather than
# closed continuations. Every endpoint has a unique residual law.
ends=json.load(open(root/'w448-endpoint-floors.json'))
endpoint_slacks=0;endpoint_rank=0;rows=[]
for c in ends:
 S=c['S'];U=c['U'];g=F(c['gap']);r=F(c['radius']);y=list(map(F,c['dual']))
 z=[sum(a*b for a,b in zip(y,P[i])) for i in S]
 assert r>0 and min(z)>=0 and sum(z)==1
 assert [i for i,t in zip(S,z) if t==0]==U
 assert sum(a*b for a,b in zip(y,[1,3,5,3,F(1,3)+g]))==r
 assert rank([P[i] for i in U])==len(U)
 assert len(c['laws'])==1
 v=list(map(F,c['laws'][0]));assert all(v[i]>=r for i in S)
 assert all(v[i]==0 for i in range(20) if i not in S)
 assert all(v[i]==r for i in S if i not in U)
 assert tuple(sum(v[i]*P[i][j] for i in range(20)) for j in range(5))==(1,3,5,3,F(1,3)+g)
 endpoint_slacks+=len(S);endpoint_rank+=len(U)
 rows.append((c['endpoint'],g,r))
assert len(rows)==11
maxima=[]
for e in range(10):
 x=[(g,r) for i,g,r in rows if i==e];g,r=max(x,key=lambda x:x[1]);assert sum(v==r for _,v in x)==1
 l=lims[e-1][1][1] if e>0 else None
 h=lims[e][0][1] if e<9 else None
 assert (l is not None and l!=r) or (h is not None and h!=r)
 maxima.append((g,r))
 print('actual endpoint',e,g,l,r,h)
assert max(maxima,key=lambda x:x[1])==(F(1,6),F(1,4))
assert sum(r==F(1,4) for g,r in maxima)==1
assert all(r<F(1,4) for _,r in maxes)
# First exceptional segment: every endpoint of the range in t satisfies
# moments and the uniform floor at both endpoint values of G.
S=[0,4,5,7,9,10]
for g in [F(0),F(1,33)]:
 for t in [3*g,F(1,6)-5*g/2]:
  v=[g/2-t+F(1,6),-3*g+3*t,3*g,F(1,2)-3*g/2-3*t,t,g+F(1,3)]
  assert all(t>=3*g for t in v)
  assert tuple(sum(v[i]*P[j][k] for i,j in enumerate(S)) for k in range(5))==(1,3,5,3,F(1,3)+g)
print('endpoint families',len(rows),'dual coordinate tests',endpoint_slacks,'independent tight columns',endpoint_rank,'all ten knots jump')
print('EXACT RATIONAL AUDIT PASSED')
