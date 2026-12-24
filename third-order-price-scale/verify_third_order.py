"""Independent exact finite-panel tests of the structural rigidity identities.
For random finite laws, direct subset recursion computes optimal hidden/revealed
values and rank crossing. No claim that finite samples prove the theorem."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb,isqrt
from random import Random
from decimal import Decimal as D,getcontext
getcontext().prec=60
rng=Random(359);checked=0;crossings=0;loss_checks=0;slacks=0;shapes=0;third=0
b=(D(2)/5).sqrt()
def dec(v):return D(v.numerator)/D(v.denominator) if isinstance(v,Q) else D(v)
def test(atoms,weights,amounts):
 global checked,crossings,loss_checks,slacks,shapes,third
 mu=sum(a*w for a,w in zip(atoms,weights));F=lambda t:sum(max(a,t)*w for a,w in zip(atoms,weights));B=max(amounts);cs=list(amounts);cs.remove(B)
 cs=[c for c in cs if F(c)>=B];m=len(cs)
 if not m or mu>=B:return
 U=(1<<m)-1;H={0:mu};R={0:B};HB={0:(F(B)+B)/2};RB={0:HB[0]};Vs=[Q(0)]*(m+1);Gs=[Q(0)]*(m+1)
 x=sum(B-max(c,mu) for c in cs)/m;y=sum(F(c)-B for c in cs)/m;base=(F(B)+B)/2;e=base-Q(5,2)*x
 assert e>=0 and 0<=x<=mu<=x+2*e and 2*x<=B<=2*x+2*e and 3*x<=F(B)<=3*x+2*e and 0<=y<=2*e/3
 assert all(c>=x for c in cs) and sum(abs(c-mu) for c in cs)/m<=4*e
 assert 2*x<=F(x) and mu+x-F(x)<=2*e and sum(min(a,mu)*w for a,w in zip(atoms,weights))==2*mu-F(mu)<=4*e
 for S in range(1,U+1):
  I=[j for j in range(m) if S>>j&1];r=len(I);t=max(cs[j] for j in I);P=[S^(1<<j) for j in I]
  H[S]=(F(t)+sum(max(cs[j],H[T]) for j,T in zip(I,P)))/(r+1)
  R[S]=(max(B,F(t))+sum(R[T] for T in P))/(r+1)
  HB[S]=(F(B)+max(B,H[S])+sum(max(cs[j],HB[T]) for j,T in zip(I,P)))/(r+2)
  RB[S]=(F(B)+R[S]+sum(RB[T] for T in P))/(r+2)
  Vs[r]+=(r+1)*(R[S]-B)/comb(m,r);Gs[r]+=(r+1)*(R[S]-max(B,H[S]))/comb(m,r)
 N=(m+1)*(m+2);assert N*(RB[U]-HB[U])==sum(Gs) and N*(RB[U]-base)==sum(Vs)
 L=m*(1-HB[U]/RB[U]);checked+=1
 if L>0:
  loss_checks+=1;assert x>0 and e<=x*(Q(m*m,N)/L-Q(5,2))
 if x>0 and any(v>=x for v in Vs[1:]):
  t=next(i for i,v in enumerate(Vs) if i and v>=x);z=D(m).sqrt();v=D(t)/z;delta=z*(D(2)/5-dec(L));K=max(delta,D('0.01'))
  assert (v-b)**2 <= 72*K*(delta*(D(5)/2*D(N)/D(m*m)+90*K/z)-b)+D('1e-48')
  assert 1/(90*K)<=v<=36*K;crossings+=1
  T=Q(m+1)-Q(t,2);V=Q(m*(m+1),2*t)-Q(t-1,2);Q0=Q(5,2)*N+V
  A=T-sum(Gs)/x;Bsl=sum(Vs)/x-V;W=N*e/x+Bsl
  assert A>=0 and Bsl>=0 and W>=0 and L*(Q0+W)==m*(T-A)
  assert (Q(2,5)-L)*Q0-(Q(m*m,5*t)+Q(m*t,2)) == m*A+L*W+2*m+Q(m,5*t)-Q(t,5)+Q(11,5)
  bound=delta*dec(Q0)/D(m*m)-b
  assert dec(A)/z+dec(L)*dec(W)/z**3+(v-b)**2/(2*v)<=bound+D('1e-48')
  if L>Q(1,5):
   assert dec(A)/z+z/5*dec(e/x)+dec(Bsl)/(5*z**3)+(v-b)**2/(2*v)<=bound+D('1e-48')
  for r in range(1,m+1):
   if r<t:
    assert Q(r+1,2)*(Q(r,t-1)*x-Vs[r])<=x*A
    assert abs(Vs[r]/x-Q(r,t))<=Q(1,t-1)+2*A/(r+1)
    shapes+=1
   elif r<=m/2:
    assert (Vs[r]/r-x/t)*Q(m*(m+1)-(r-1)*r,2)<=x*Bsl
    assert abs(Vs[r]/x-Q(r,t))<=Q(4*r,m*m)*Bsl
    shapes+=1
  inc=[Vs[r]-Vs[r-1] for r in range(1,m+1)]
  assert all(a<=b for a,b in zip(inc,inc[1:])) and all(a<=r*y for r,a in enumerate(inc,1))
  ar=inc[t-1]/x
  assert ar>=Q(1,t)
  assert Q((m-t)*(m-t+1),2)*(ar-Q(1,t))<=Bsl
  for k0 in range(1,t+1):
   assert Q(k0,t)-y/x*Q(k0*(k0+1),2)<=t*(ar-Q(1,t))
   if t<=m/2 and L>Q(1,5):
    minb=min(3*z/D(20*k0*t),D(k0)*z/D(80*t*t))
    assert minb<=z/5*dec(e/x)+dec(Bsl)/(5*z**3)+D('1e-48')
   third+=1
  slacks+=1
for _ in range(150):
 m=rng.randrange(2,10);atoms=[Q(0),Q(rng.randrange(1,10),2),Q(rng.randrange(10,100),2)];raw=[rng.randrange(1,20) for _ in atoms];weights=[Q(i,sum(raw)) for i in raw];mu=sum(a*w for a,w in zip(atoms,weights));B=mu+Q(rng.randrange(1,8),10)*mu;cs=[B]+[mu*Q(rng.randrange(5,15),10) for _ in range(m)];test(atoms,weights,cs)
# Carefully chosen genuinely near-affine finite 2-point laws exercise loss.
for m in range(1,11):
 for q in (Q(1,30),Q(1,1000),Q(1,10000)):
  B=Q(2)-q;test([Q(0),1/q],[1-q,q],[B]+[Q(1)+Q(j%3,20) for j in range(m)])
print('exact finite panel checks',checked,'positive loss',loss_checks,'crossing quantitative',crossings,'exact joint slack identities',slacks,'exact rank shape checks',shapes,'third-order increment checks',third)

# Exact constructive rational bound at integer square-root/square-root horizons.
for w in [2,3,4,10,20,100,1000,50000,100000]:
 z=w*w;m=z*z;t=int(b*D(z));A=z*w;p=Q(1,z**4)
 if t<4 or A>=m:continue
 N=(m+1)*(m+2);S=(1-p)*(m-Q(t-1,2)-Q(2*(m+1),A+1)-Q(m-A,A+1))-Q(A,t);C=Q(5,2)+Q(1,2*t)
 delta=z*(Q(2,5)-Q(m)*S/(N*C));assert dec(delta)<=2*b/5+D(10)/D(w)
 print('constructive exact rational rate',m,'scaled remainder',float(D(w)*(dec(delta)-2*b/5)))
