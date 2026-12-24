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
b=(D(2)/5).sqrt(); exact_joint=0; exact_scaled=0; exact_geometry=0; exact_concavity=0; exact_tail=0; exact_product=0; exact_chord=0
def dec(v):return D(v.numerator)/D(v.denominator) if isinstance(v,Q) else D(v)
def test(atoms,weights,amounts):
 global checked,crossings,loss_checks,slacks,shapes,third,exact_joint,exact_scaled,exact_geometry,exact_concavity,exact_tail,exact_product,exact_chord
 mu=sum(a*w for a,w in zip(atoms,weights));F=lambda t:sum(max(a,t)*w for a,w in zip(atoms,weights));B=max(amounts);cs=list(amounts);cs.remove(B)
 cs=[c for c in cs if F(c)>=B];m=len(cs)
 if not m or mu>=B:return
 U=(1<<m)-1;H={0:mu};R={0:B};HB={0:(F(B)+B)/2};RB={0:HB[0]};Vs=[Q(0)]*(m+1);Gs=[Q(0)]*(m+1)
 x=sum(B-max(c,mu) for c in cs)/m;y=sum(F(c)-B for c in cs)/m;base=(F(B)+B)/2;e=base-Q(5,2)*x
 assert e>=0 and 0<=x<=mu<=x+2*e and 2*x<=B<=2*x+2*e and 3*x<=F(B)<=3*x+2*e and 0<=y<=2*e/3
 assert all(c>=x for c in cs) and sum(abs(c-mu) for c in cs)/m<=4*e
 if x>0 and B<=3*x:
  base_surplus=max(Q(0),F(mu)-B)
  high=[max(Q(0),F(c)-B-base_surplus) for c in cs]
  assert Q(5,2)*sum(high)/m<=e and Q(3,2)*base_surplus<=e
  exact_geometry+=1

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

  assert all(inc[j+2]+inc[j]<=2*inc[j+1] for j in range(len(inc)-2))
  exact_concavity+=max(0,m-2)
  for r0 in range(t,m+1):
   assert Q((m-r0)*(m-r0+1),2)*(inc[r0-1]/x-Q(1,t))<=Bsl
   exact_tail+=1
  for k0 in range(1,t-1):
   Gk=Q(k0,t-1)-Vs[k0]/x
   assert Q(t-k0,2)*Gk<=A
   exact_chord+=1
  # Whole joint certificate in exact arithmetic, independently of Lean.
  # Multiplying by z removes the irrational crossing constant:
  # S*z minus the crossing square*z equals (2/5-L)*Q0/m - (m/(5t)+t/2).
  if L>0 and B<=3*x:
   b0=max(Q(0),F(mu)-B)/x
   high=[max(Q(0),(F(c)-B)/x-b0) for c in cs]
   Y=sum(high)/m; M=max(high); p=inc[t-1]/x; full=inc[-1]/x
   assert M==max(Q(0),full-b0)
   q=e/x
   for k in range(1,t-1):
    P=k*p-Vs[k]/x
    assert P>=0
    assert Q(t-k,2)*(P+k*(Q(1,t-1)-p))<=A
    assert Q((m-t)*(m-t+1),2)*P/t<=Bsl
    exact_joint+=1
    if M>0:
     s=1-Y/M-Q(k,m-k)
     if s>=0:
      J=k*(p-b0-M)+M*sum(s**j for j in range(1,k+1))
      assert J<=P
      # Equivalent to scaled budget after multiplying by z/w, omitting
      # the nonnegative crossing square. Uses exact z^2=m throughout.
      C=Q(t-k,2);E=L*Q((m-t)*(m-t+1),2*m*t)
      rhs=(Q(2,5)-L)*Q0/m-Q(m,5*t)-Q(t,2)
      lhs=(C+E)*J+C*k*(Q(1,t-1)-p)+Q(5,2)*L*m*Y
      assert lhs<=rhs
      exact_scaled+=1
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


# Independent product-sampling lower bound for arbitrary bounded nonnegative surplus populations.
for run in range(500):
 m=rng.randrange(3,35)
 ys=[Q(rng.randrange(0,51),50) for _ in range(m)]
 M=max(ys)
 if not M:continue
 y=sum(ys)/m
 zs=[1-v/M for v in ys]
 prod=[Q(1)]+[Q(0)]*m
 for v in zs:
  for i in range(m,0,-1):prod[i]+=v*prod[i-1]
 K=rng.randrange(1,m)
 p=1-y/M-Q(K,m-K)
 if p<0:continue
 ys.sort()
 for j in range(1,K+1):
  actual=sum(ys[i]*comb(i,j-1) for i in range(j-1,m))/comb(m,j)
  assert prod[j]/comb(m,j)>=p**j
  assert actual<=M*(1-prod[j]/comb(m,j))<=M*(1-p**j)
  exact_product+=1
print('exact high-surplus geometry',exact_geometry,'concavity checks',exact_concavity,'late-cap bounds',exact_tail,'hidden chord bounds',exact_chord,'product/max bounds',exact_product)

print('exact joint transient checks',exact_joint,'exact combined scaled certificates',exact_scaled)

# Targeted exact grouped near-affine populations exercise the mesoscopic
# joint budget at much larger ranks than direct enumeration allows.
groupcases=groupjoint=groupscaled=0
for m in [16,25,36,49,64,100,144,225]:
 for A0 in sorted({1,2,m//8,m//4,m//2, isqrt(m)}):
  if not 0<A0<m:continue
  for h in sorted({max(2,isqrt(m)//2),isqrt(m),2*isqrt(m)}):
   p0=Q(1,m*m); q0=1-p0; B=1+q0; F=lambda c:1+q0*c
   d=q0-Q(A0,m*h); C=(B+F(B))/2; e=C-Q(5,2)*d
   if d<=0 or B>3*d:continue
   v=[Q(0)];g=[Q(0)];incs=[]
   for r in range(1,m+1):
    inc=q0/h*(1-(Q(comb(m-A0,r),comb(m,r)) if r<=m-A0 else 0))
    incs.append(inc);v.append(v[-1]+inc)
    g.append(sum((Q(comb(A0,i)*comb(m-A0,r-i),comb(m,r))*min(q0*Q((r+1)*i,h*(i+1)),q0-Q(i,h*r))
     for i in range(max(0,r-m+A0),min(A0,r)+1)),Q(0)))
   if v[-1]<d:continue
   t=next(i for i in range(1,m+1) if v[i]>=d)
   N=(m+1)*(m+2);R=C+sum(v)/N;L=m*sum(g)/(N*R)
   if L<=0:continue
   As=Q(m+1)-Q(t,2)-sum(g)/d;Ds=sum(v)/d-Q(m*(m+1),2*t)+Q(t-1,2)
   Q0=Q(5,2)*N+Q(m*(m+1),2*t)-Q(t-1,2)
   M=q0/(h*d);Y=Q(A0,m)*M;baseline=0;pt=incs[t-1]/d
   assert 5*Y/2<=e/d and L*(Q0+N*e/d+Ds)==m*(Q(m+1)-Q(t,2)-As)
   groupcases+=1
   for k in range(1,t-1):
    P=k*pt-v[k]/d
    assert P>=0 and Q(t-k,2)*(P+k*(Q(1,t-1)-pt))<=As
    assert Q((m-t)*(m-t+1),2)*P/t<=Ds
    groupjoint+=1
    s=1-Y/M-Q(k,m-k)
    if s>=0:
     J=k*(pt-M)+M*sum(s**j for j in range(1,k+1))
     assert J<=P
     C1=Q(t-k,2);E=L*Q((m-t)*(m-t+1),2*m*t)
     rhs=(Q(2,5)-L)*Q0/m-Q(m,5*t)-Q(t,2)
     lhs=(C1+E)*J+C1*k*(Q(1,t-1)-pt)+Q(5,2)*L*m*Y
     assert lhs<=rhs
     groupscaled+=1
print('targeted grouped panels',groupcases,'joint transient',groupjoint,'scaled certificates',groupscaled)
