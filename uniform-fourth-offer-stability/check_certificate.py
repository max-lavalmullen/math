"""Exact certificate check independent of generator, and exact finite-law smoke tests."""
from fractions import Fraction as F
import json
from pathlib import Path
from itertools import permutations
from functools import lru_cache
import random
from functools import total_ordering
@total_ordering
class Qs:
 def __init__(self,a,b=0):self.a=F(a);self.b=F(b)
 def __add__(x,y):
  y=to(y);return Qs(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __neg__(x):return Qs(-x.a,-x.b)
 def __sub__(x,y):return x+-to(y)
 def __rsub__(x,y):return to(y)+-x
 def __mul__(x,y):
  y=to(y);return Qs(x.a*y.a+102*x.b*y.b,x.a*y.b+x.b*y.a)
 __rmul__=__mul__
 def __truediv__(x,y):
  y=to(y);d=y.a*y.a-102*y.b*y.b;return x*Qs(y.a/d,-y.b/d)
 def __eq__(x,y):
  y=to(y);return x.a==y.a and x.b==y.b
 def __lt__(x,y):
  z=x-to(y);a,b=z.a,z.b
  if a>=0 and b>=0:return False
  if a<=0 and b<=0:return a<0 or b<0
  return a*a>102*b*b if a<0 else a*a<102*b*b
 def __hash__(x):return hash((x.a,x.b))
 def __float__(x):return float(x.a)+float(x.b)*102**.5
def to(x):return x if isinstance(x,Qs) else Qs(x)
def pair(x):return Qs(*x)
zero=Qs(0);one=Qs(1)
D=json.load(open(Path(__file__).with_name('certificate.json')))
# Every multiplier verified nonnegative and residual identity coefficient-wise.
rhs={}
for i,lam in D['dual']:
 l=pair(lam);assert l>=0
 for k,x in D['constraints'][i].items():rhs[k]=rhs.get(k,zero)+l*pair(x)
lhs={k:pair(v) for k,v in D['objective'].items()};lhs['const']=-pair(D['bound'])
assert {k:v for k,v in lhs.items() if v!=0}=={k:v for k,v in rhs.items() if v!=0}
print('34 multipliers and all coefficient identities exact')
# Reconstruct all shape inequalities independently from strike coordinates.
g={name:pair(t) for t,name in D['g']}
def diff(a,b):return {a:one,b:-one}
def C(i):return {k:pair(x) for k,x in D['constraints'][i].items()}
# Independently recover normalized profile monotonicity and secants.
order=[('const',zero),*[(name,pair(t)) for t,name in D['g']]]
for j in range(9):assert C(j)==diff(order[j][0],order[j+1][0])
assert C(9)=={order[-1][0]:one}
for j in range(8):
 x,y,z=order[j:j+3];aa=one/(y[1]-x[1]);bb=one/(z[1]-y[1])
 assert C(10+j)=={x[0]:aa,y[0]:-aa-bb,z[0]:bb}
print('All 18 normalized profile slacks independently reconstructed')
for k,K in enumerate(D['knots'][:3]):
 t=list(map(pair,K));u=[f'u{k}_{j}' for j in range(len(t))];lam=f'lam{k}'
 off=18+13*k
 assert C(off)=={lam:one} and C(off+1)=={u[-1]:one}
 for j in range(4):
  assert C(off+2+j)==diff(u[j],u[j+1])
  assert C(off+6+j)=={lam:t[j+1]-t[j],u[j]:-one,u[j+1]:one}
 for j in range(3):
  a=one/(t[j+1]-t[j]);b=one/(t[j+2]-t[j+1])
  assert C(off+10+j)=={u[j]:a,u[j+1]:-a-b,u[j+2]:b}
assert C(73)=={'kap':one}
assert C(74)=={'a0shift':one}
assert C(75)=={'a1shift':one,'a0shift':-one}
assert C(76)=={'a1shift':one,'const':-one}
assert C(77)=={'a0shift':one,'const':one,'a1shift':-one}
print('All 39 contamination shape slacks and nonnegative spike-rate slack reconstructed')
# Fixed-seed independent finite laws, including unbounded-scale signed shifts
# represented here by finite signed support, clipped to zero.
rng=random.Random(345)
def avgmax(L,t):return sum((p*max(x,t) for x,p in L),zero)
def mean(L):return sum((p*x for x,p in L),zero)
def dist(n,lo,hi):
 v=[Qs(F(rng.randint(lo,hi),8)) for _ in range(n)]
 w=[rng.randint(1,8) for _ in v];return [(x,Qs(F(k,sum(w)))) for x,k in zip(v,w)]
def ev(x,v):return sum((pair(c)*(one if k=='const' else v[k]) for k,c in x.items()),zero)
def value(stages):
 @lru_cache(None)
 def H(S):
  if not S:return zero
  return sum((stages[i](H(tuple(j for j in S if j!=i))) for i in S),zero)/len(S)
 @lru_cache(None)
 def R(S):
  if not S:return zero
  return stages[S[0]](R(S[1:]))
 return H((0,1,2,3)),sum((R(S) for S in permutations(range(4))),zero)/24
s=Qs(0,1);a=(24-2*s)/7;c=1+a/2;q=(23-2*s)/11;rho=(267+4*s)/321;gamma=(27-2*s)/321
mins=None;worst=0;count=0
for k in range(100):
 cont=[dist(3,0,40) for _ in range(3)];L,Cc,Hh=[dist(3,-32,32) for _ in range(3)];Y=dist(3,1,80);M=mean(Y);Z0=dist(3,0,32)
 lam=[Qs(F(rng.randint(0,16),8)) for _ in range(3)]
 da,dq=[Qs(F(rng.randint(-8,8),8)) for _ in range(2)]
 kap=Qs(F(rng.randint(0,16),8));v={'kap':kap,'da':da,'dq':dq,'dl':mean(L),'dc':mean(Cc),'dh':mean(Hh),'a0shift':mean(Z0),'a1shift':avgmax(Z0,one)}
 for i in range(3):
  v[f'lam{i}']=lam[i]
  for j,t in enumerate(D['knots'][i]):
   t=pair(t);v[f'u{i}_{j}']=lam[i]*(avgmax(cont[i],t)-t)
 for name,t in g.items():v[name]=(avgmax(Y,t)-t)/M
 for name,u,w in D['max']:
  key=next(iter(u));assert key in ('dl','dc','dh')
  v[name]=avgmax({'dl':L,'dc':Cc,'dh':Hh}[key],ev(w,v))
 gap=ev(D['objective'],v)
 assert all(ev(x,v)>=0 for x in D['constraints'])
 assert gap>=gamma
 mins=gap if mins is None else min(mins,gap)
 for e in [Qs(F(1,1000)),Qs(F(1,10000)),Qs(F(1,100000))]:
  aa=a+e*da;qq=q+e*dq;eta=kap*e+e*e
  assert aa>0 and 0<qq<1 and 0<e/M<1
  z0=[(e*x,p) for x,p in Z0]
  base0=lambda t:eta*max(aa/eta,t)+(1-eta)*avgmax(z0,t)
  bL=[(max(zero,a+e*x),p) for x,p in L];bC=[(max(zero,c+e*x),p) for x,p in Cc]
  bH=[(max(zero,one+e*x),p) for x,p in Hh]
  base1=lambda t:(1-qq)*avgmax(bL,t)+qq*avgmax(bC,t)
  base2=lambda t:avgmax(bH,t)
  stages=[lambda t,i=i,Ff=Ff:(1-e*lam[i])*Ff(t)+e*lam[i]*avgmax(cont[i],t) for i,Ff in enumerate([base0,base1,base2])]
  stages.append(lambda t:(1-e/M)*t+e/M*avgmax(Y,t))
  h,r=value(stages);err=abs(float((h-rho*r)-e*gap))/float(e*e)
  worst=max(worst,err);count+=1
  assert h-rho*r>0
print('exact finite checks',count,'minimum directional gap',float(mins),'max scaled quadratic error',worst)

# A single fixed first-three family, with deliberately changing fourth laws.
# Each actual marginal is nonnegative, mean exactly e. Check exact finite DP.
margins=[]
for k in range(1,9):
 e=Qs(F(1,10**k));aa=a-e*a/2;eta=e*e
 bL=a+e*(1-a)/2;bC=c-e*a/4
 st0=lambda t:eta*max(aa/eta,t)+(1-eta)*t
 st1=lambda t:(1-q)*max(bL,t)+q*max(bC,t)
 st2=lambda t:max(one,t)
 candidates=[[(e,one)],[(a/2,e/(a/2)),(zero,one-e/(a/2))],[(one/e,e*e),(zero,one-e*e)],[(e/2,Qs(F(1,2))),(3*e/2,Qs(F(1,2)))]]
 for Y in candidates:
  assert mean(Y)==e
  h,r=value([st0,st1,st2,lambda t:avgmax(Y,t)])
  margins.append(float((h/r-rho)/e));assert h/r>rho
print('varying fourth-law exact tests',len(margins),'min ratio slope',min(margins),'target',float(gamma/Qs(F(391,77),F(-57,154))))
