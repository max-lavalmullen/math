from fractions import Fraction as F
import json
from pathlib import Path
D=json.load(open(Path(__file__).with_name('certificate.json')))
J=json.load(open(Path(__file__).with_name('symbolic.json')))
Z=(F(0),F(0));one=(F(1),F(0));S=(F(0),F(1))
def Q(x):return tuple(map(F,x))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[0],-x[1])
def sub(x,y):return add(x,neg(y))
def mul(x,y):return (x[0]*y[0]+102*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def inv(x):
 d=x[0]**2-102*x[1]**2
 return (x[0]/d,-x[1]/d)
def ev(x,s):return x[0]+x[1]*s
sl=F(10099504938,10**9);su=F(10099504939,10**9)
assert sl**2<102<su**2
def nonneg(x):return min(ev(x,sl),ev(x,su))>=0
def coeffs(v):return {k:Q(x) for k,x in v.items()}
def lin(d,v):
 r=Z
 for k,x in d.items():r=add(r,mul(x,v[k]))
 return r
def csum(x,y):
 r=x.copy()
 for k,a in y.items():r[k]=add(r.get(k,Z),a)
 return {k:v for k,v in r.items() if v!=Z}
def scale(v,a):return {k:mul(x,a) for k,x in v.items()}
strikes={i:Q(st) for st,i in J['g']}
# Exact independent convex slack reconstruction.
for i,abcs in [(11,(3,1,0)),(12,(1,0,2)),(13,(0,2,6)),(14,(2,6,4)),(15,(6,4,5))]:
 a,b,c=['g'+str(j) for j in abcs]
 x=inv(sub(strikes[b],strikes[a]));y=inv(sub(strikes[c],strikes[b]))
 assert coeffs(D['constraints'][i])=={a:x,b:neg(add(x,y)),c:y}
rhs={}
for i,lam in D['dual']:
 l=Q(lam);assert nonneg(l);rhs=csum(rhs,scale(coeffs(D['constraints'][i]),l))
lhs=coeffs(D['objective']);lhs['const']=neg(Q(D['bound']))
assert rhs==lhs
print('18 exact positive weights, all five secant slacks reconstructed, coefficient identity exact')
a=Q(['24/7','-2/7'])
v={'const':one,'da':scale({'a':a},Q(['-1/2','0']))['a'],'dl':mul(sub(one,a),Q(['1/2','0'])),'dc':mul(a,Q(['-1/4','0'])),'dq':Z}
v.update({k:Z for k in strikes})
for name,op1,op2 in J['max']:
 x=lin(coeffs(op1),v);y=lin(coeffs(op2),v)
 assert nonneg(sub(x,y)) or nonneg(sub(y,x))
 v[name]=x if nonneg(sub(x,y)) else y
assert lin(coeffs(D['objective']),v)==Q(D['bound'])
assert all(lin(coeffs(D['constraints'][i]),v)==Z for i,_ in D['dual'])
print('sharp witness: every active certificate slack is zero')
