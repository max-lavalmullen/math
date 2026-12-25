"""Supplemental exact rational checks for the residue-dependent theorem.

All mathematical claims in the paper are proved by the Lean project;
the finite checks here independently audit the formulas and examples.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

A, B = F(49,324), F(23,324)
SLOPE = (F(-49,324), F(1,324), F(-2,27))
INTERCEPT = (F(0), F(25,324), F(25,324))
C2 = (F(343,11664), F(893,11664), F(89,972))
def Q(x): return A*sum(z*z for z in x)+B*sum(x[i]*x[j] for i in range(3) for j in range(i))
def P(x): return Q(x)-prod(x)
def R(s,x):
    return s*sum(x)-F(7,24)*s*sum(z*z for z in x)-F(29,24)*s*sum(x[i]*x[j] for i in range(3) for j in range(i))

contacts = [(F(0),)*3,(F(2,3),)*3] + [tuple(F(11,21) if i==j else -F(1,3) for i in range(3)) for j in range(3)]
for s,k,c in zip(SLOPE,INTERCEPT,C2):
    assert k-7*s/36 == c
    assert all(P(x)==0 and R(s,x)==0 for x in contacts)
num=0
for r,(s,k) in enumerate(zip(SLOPE,INTERCEPT)):
    for a in product(range(-10,11),repeat=3):
        x=tuple(F(z)-F(r,3) for z in a)
        assert Q(x)>=k+s*sum(x)
        num+=1
print(num,"exact integer-lattice envelope checks; contact and coefficient identities verified")

lowoffset = [(-F(1),F(0),F(0)),(-F(1,3),)*3,(F(1,3),-F(2,3),-F(2,3))]
highoffset = [(F(0),)*3,(F(2,3),-F(1,3),-F(1,3)),(F(1,3),F(1,3),-F(2,3))]
for r in range(3):
    assert F(7,36)*Q(lowoffset[r])+F(29,36)*Q(highoffset[r])==C2[r]

accepted=0
for L in range(3,5001):
    r=L%3; n=L//3
    j=(6*L+3)//7; a=F(j,L);t=F(1,L)
    assert abs(a-F(6,7))<=t
    ec,ed=[(1,0),(0,1),(1,1)][r]
    a1=(1-a)*(3-a);b1=2+t
    a2=a*a-ed*t*t*(3-a)/2;b2=t*(ec-ed-ed*t/2)
    u=F(2,3);v=u-ed*t
    delta=a2*b1-a1*b2
    assert delta!=0
    alpha=(v*b1-u*b2)/delta;c=(u*a2-v*a1)/delta
    beta=(c+(1-a)*alpha)/2;w=t*alpha;b=t*beta;d=1-w-b-c
    assert a1*alpha+b1*c==u and a2*alpha+b2*c==v
    if min(w,b,c,d)<0:
        assert L<10
        continue
    low,high=[((n-1,n,n),(n,n,n)),((n,n,n),(n+1,n,n)),((n+1,n,n),(n+1,n+1,n))][r]
    rows=[(j,0,0),(L,L,L),low,high]
    weights=[w,b,c,d]
    assert sum(weights)==1
    assert all(0<=z<=L for row in rows for z in row)
    # Exact same-block and cross-block joint success rates after cyclic shifts.
    assert sum(W*F(sum(row),3*L) for W,row in zip(weights,rows))==F(1,3)
    assert sum(W*F(sum(z*(z-1) for z in row),3*L*(L-1)) for W,row in zip(weights,rows))==F(1,9)
    assert sum(W*F(sum(row)**2-sum(z*z for z in row),6*L**2) for W,row in zip(weights,rows))==F(1,9)
    x=[tuple(F(z,L)-F(1,3) for z in row) for row in rows]
    assert sum(W*sum(z*z for z in row) for W,row in zip(weights,x))==2*t/3
    assert sum(W*R(SLOPE[r],row) for W,row in zip(weights,x))==-7*SLOPE[r]*t/36
    E=sum(W*(1-F(prod(L-z for z in row),L**3)) for W,row in zip(weights,rows))
    loss=L**2*(F(19,27)+F(49,486*L)-E)
    assert loss==sum(W*P(row)/t**2 for W,row in zip(weights,x))
    assert loss==(w*A*(a-F(6,7))**2/t**2+c*(Q(lowoffset[r])-t*prod(lowoffset[r]))+
                  d*(Q(highoffset[r])-t*prod(highoffset[r])))
    assert loss>=0
    accepted+=1
print(accepted,"exact feasible integer-count witness panels through L=5000, all moments, dual-deficit and scaled-loss formulas verified")
