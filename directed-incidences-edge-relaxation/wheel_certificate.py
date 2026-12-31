from itertools import product
from fractions import Fraction as F
from collections import defaultdict
edges=[(i,(i+1)%5) for i in range(5)]+[(i,5) for i in range(5)]
p=[[0,9,1,10],[0,4,6,10]] # correct? previous probs row for b=.6: [0,.4,.6,1]
def outcomes(x,y):
  return sorted(set([(10,0),(0,10)]+[(10-P[x],P[y]) for P in p]+[(P[x],10-P[y]) for P in p]))
def dual(x,y,w,z):return max(w*u+z*v for u,v in outcomes(x,y))
best=-1;ens=[]
for S in product(range(4),repeat=6):
  sc=sum(dual(S[i],S[j],11 if k<5 else 22,11 if k<5 else 20) for k,(i,j) in enumerate(edges))
  if sc>best:best=sc;ens=[]
  if sc==best:ens.append(S)
print('max',best,'number of encoders',len(ens))
# all max profiles: rim point sum over 10 incidences, spokes endpoint sums over 5 each
profiles={}
for S in ens:
  ds=[]
  for k,(i,j) in enumerate(edges):
    w,z=(11,11) if k<5 else (22,20)
    choices=[(u,v) for u,v in outcomes(S[i],S[j]) if w*u+z*v==dual(S[i],S[j],w,z)]
    ds.append(choices)
  for rr in product(*ds):
    r=sum(u+v for u,v in rr[:5]);s=sum(u for u,v in rr[5:]);h=sum(v for u,v in rr[5:])
    profiles.setdefault((r,s,h),(S,rr))
print('profiles',len(profiles))
# exact solve for 1-3 profile mixture
from itertools import combinations
import sympy as sp
target=sp.Matrix([sp.Rational(2903,32),sp.Rational(2903,64),sp.Rational(2903,64)])
for k in [1,2,3]:
  for P in combinations(profiles,k):
    mat=sp.Matrix([[1]*k]+[[p[i] for p in P] for i in range(3)])
    try:w,params=mat.gauss_jordan_solve(sp.Matrix([1,*target]))
    except ValueError:continue
    if len(params)==0 and all(x>=0 for x in w):
      for p_,w_ in zip(P,w):print(w_,p_,profiles[p_])
      break
  else:continue
  break
# Balanced lower 91/100: max edge dual using weights3,4
best=-1;profiles2={}
for S in product(range(4),repeat=6):
  r=sum(dual(S[i],S[j],1,1) for i,j in edges[:5]);s=sum(dual(S[i],S[j],1,1) for i,j in edges[5:]);sc=3*r+4*s
  if sc>best:best=sc;profiles2={}
  if sc==best:profiles2.setdefault((r,s),S)
print('balanced best',best,'profiles2',profiles2)
