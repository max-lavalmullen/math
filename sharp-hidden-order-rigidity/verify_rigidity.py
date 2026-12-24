"""Supplementary exact rational checks; the Lean project proves the statements."""
from fractions import Fraction as Q
from math import comb
from random import Random
R=Random(366)
geo=0; group=0; ranks=0;reciprocal=0
for run in range(1500):
    atoms=[Q(0),Q(R.randint(1,20),4),Q(R.randint(30,180),4)]
    raw=[R.randint(1,20) for _ in atoms];weights=[Q(i,sum(raw)) for i in raw]
    F=lambda t:sum(p*max(x,t) for x,p in zip(atoms,weights))
    M=lambda t:sum(p*min(x,t) for x,p in zip(atoms,weights))
    mu=F(0);B=mu*Q(R.randint(10,25),10)
    cs=[mu*Q(R.randint(3,25),10) for _ in range(R.randint(2,20))]
    if run>=1200:
        spike=Q(1,R.randint(30,300)); atoms=[Q(0),1/spike]; weights=[1-spike,spike]; mu=F(0);B=2-spike
        cs=[Q(1)+Q(R.randint(0,8),100) for _ in range(R.randint(2,20))]
    cs=[c for c in cs if c<=B and F(c)>=B]
    if not cs: continue
    n=len(cs);avg=lambda a:sum(a,Q(0))/n
    d=avg(B-max(c,mu) for c in cs);J=avg(max(0,c-mu) for c in cs);e=(B+F(B))/2-Q(5,2)*d
    a0=max(0,F(mu)-B);Y=avg(max(0,F(c)-B-a0) for c in cs)
    assert B==d+mu+J and e==Q(3,2)*(mu-d)+J-M(B)/2
    assert Y<=J and min(cs)>=d+J
    if d>0 and B<=Q(5,2)*d:
        assert e>=Q(3,2)*Y+J+Q(3,2)*a0+M(d)/4
        for eps in (Q(1,100),Q(1,2),Q(1)):
            assert sum(p for x,p in zip(atoms,weights) if x>=eps*d)<=M(d)/(eps*d)
        geo+=1
for _ in range(100):
    m=R.randint(5,100);a=R.randint(0,m);t=R.randint(1,m);q=Q(R.randint(0,100),100)
    P=q*Q(m+1,t*(a+1));C=6*q*Q((m+1)*(m+2)*(m+3),t*(a+1)*(a+2)*(a+3));g=[]
    for r in range(1,m+1):
        ps=[(i,Q(comb(a,i)*comb(m-a,r-i),comb(m,r))) for i in range(max(0,r-(m-a)),min(a,r)+1)]
        assert sum(p for i,p in ps)==1
        for j in (1,2,3):
            from math import prod
            assert sum(p/Q(prod(i+k for k in range(1,j+1))) for i,p in ps)<=Q(prod(m+k for k in range(1,j+1)),prod((a+k)*(r+k) for k in range(1,j+1)))
            reciprocal+=1
        val=sum(p*min(q*Q((r+1)*i,t*(i+1)),q-Q(i,t*r)) for i,p in ps)
        if r<=t:assert val>=q*Q(r,t)-P-Q(a,t*m)
        else:assert val>=q-min(P,C/Q((r+1-t)**2))-Q(a,t*m)
        g.append(val);ranks+=1
    for k in (0,(m-t)//2,m-t):
        assert sum(g)>=q*(m-Q(t-1,2)-Q(m+1,a+1))-k*P-C/(k+1)-Q(a,t)
        group+=1
print(f"Passed {geo} near-sharp price and probability cases; {reciprocal} reciprocal factorial moment bounds; {ranks} exact rank bounds; {group} summed transition bounds.")
