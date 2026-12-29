"""Exact rational check of both stopping sums and the arithmetic progressions.
Independent full permutation recursion for small panels complements the
cardinality formula tests. This audit is not a substitute for Lean."""
from fractions import Fraction as Q
from itertools import permutations
from functools import lru_cache
from math import factorial
import random
def direct(k,U,V):
    stages=[lambda t:t+1 for _ in range(k)]+[lambda t:max(U,t),lambda t:max(V,t)]
    @lru_cache(None)
    def H(left):
        if not left:return Q(0)
        return sum(stages[i](H(tuple(j for j in left if j!=i))) for i in left)/len(left)
    def R(order):
        t=Q(0)
        for i in reversed(order):t=stages[i](t)
        return t
    ids=tuple(range(k+2))
    return H(ids),sum(map(R,permutations(ids)))/factorial(k+2)
def sums(k,U,V):
    H=R=Q(k,3)
    C=(k+1)*(k+2)
    for m in range(k+1):
        for q,r in ((U,V),(V,U)):
            vals=[m+max(Q(0),r-j) for j in range(m+1)]
            H+=Q(m+1,C)*max(q,sum(vals)/(m+1))
            R+=sum(max(q,z) for z in vals)/C
    return H,R
def A(k,t):return sum((k-j+1)*max(Q(0),j-t) for j in range(k+1))
def B(k,t):return sum((m+1)*max(Q(0),Q(m,2)-t) for m in range(k+1))
def closed_A(k,t):
    r=t.numerator//t.denominator;n=k-r;a=t-r
    return Q(n*(n+1)*(n+2),6)-a*Q(n*(n+1),2)
def closed_B(k,t):
    x=2*t;r=x.numerator//x.denominator;n=k-r;b=x-r
    return Q(n*(n+1)*(2*n+1),12)+(r+1-b)*Q(n*(n+1),4)-b*Q((r+1)*n,2)
rng=random.Random(470)
for k in range(1,6):
    for _ in range(20):
        U=Q(rng.randrange(0,4*k+1),4);V=U+Q(rng.randrange(0,4*k+1),4)
        assert direct(k,U,V)==sums(k,U,V)
for _ in range(2000):
    k=rng.randrange(1,101)
    U=Q(k*rng.randrange(668,1001),1000)
    D=k-U+(U/2-(k-U))*Q(rng.randrange(1001),1000)
    V=U+D
    H,R=sums(k,U,V);C=(k+1)*(k+2)
    assert C*R==C*(Q(k,2)+V)+A(k,D)
    assert C*(R-H)==A(k,D)-B(k,D)-A(k,U)
    assert A(k,D)==closed_A(k,D) and A(k,U)==closed_A(k,U)
    assert B(k,D)==closed_B(k,D)
    x=1-U/k;d=D/k
    P=(3*d*d-5*d**3-x**3)/6;Q2=(d-d*d-x*x)/2
    W=(10-6*x+3*d+3*d*d-d**3)/6;W2=(d*d+4*d-6*x+10)/2
    assert abs((R-H)/R-P/W-(Q2-P/W*W2)/(W*k))<=Q(60200,k*k)
# Strict sign certificate on the coarse box, without floating point.
xl,xh=Q(170,1000),Q(172,1000);dl,dh=Q(387,1000),Q(389,1000)
lh=Q(1468,100000)
assert (dl-dh*dh-xh*xh)/2-lh*(dh*dh+4*dh-6*xl+10)/2 > 0
print('100 full permutation panel checks, 2000 exact main-regime and uniform remainder checks, positive correction certificate')
