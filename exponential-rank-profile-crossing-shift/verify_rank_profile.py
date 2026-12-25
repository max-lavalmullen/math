"""Supplementary exact finite rank-slack checks; quantified results are proved in Lean."""
from fractions import Fraction as F
from random import Random
import math
rng=Random(123)
count=0
for m in range(32,101):
    for trial in range(35):
        # Construct nonnegative nondecreasing rank increments with a minimal crossing.
        raw=sorted(F(rng.randrange(1,101),100) for _ in range(m))
        scale=F(1,rng.randrange(5,20));a=[x*scale for x in raw]
        V=[F(0)]
        for x in a: V.append(V[-1]+x)
        t=next((r for r in range(1,m+1) if V[r]>=1),None)
        if t is None or t<16: continue
        p=a[t-1];k=max(1,t//8);r0=t//4;r1=t//2
        if not (k<=r0<=r1<t):continue
        dr=[p*r-V[r] for r in range(t+1)]
        f=[(p-a[j])*F(rng.randrange(3,11),10) for j in range(k)]
        E=F(rng.randrange(0,4),10000)
        L=sum(f);S=L-E;A=1+S
        if A<0 or p*r1>A:continue
        g=[min(F(1),V[r]) for r in range(1,m+1)]
        M=sum(L-sum(f[:r]) for r in range(1,k+1))
        Gstar=m-A*A/(2*p)+A/2+M
        gs=Gstar-sum(g)
        assert gs >= (r1-r0)*(dr[r0]-S)>=0
        assert dr[t]>=dr[k]>=S
        if t>=128 and k<=t//8:
            assert t*(dr[t]-S)<=128*gs
        for j in range(k):
            assert abs(p-a[j]-f[j])<=dr[k]-S+E
        assert 0<=V[t]-1<=p
        count+=1
# Exact integer windows independently verified for every t>=128 up to 10000.
for t in range(128,10001):
    k=t//8;r0=t//4;r1=t//2
    assert k<r0<=r1<=t and t-r0<=15*(r0-k) and t<=8*(r1-r0)
print(f'{count} exact rational rank amplification/overshoot checks; 9873 integer window checks.')
# Independent floating check only for the elementary uniform exp inequality.
for _ in range(20000):
    a=10**rng.uniform(-4,4);b=10**rng.uniform(-4,4);t=10**rng.uniform(-4,4)
    assert abs(math.exp(-a*t)-math.exp(-b*t))<=abs(a-b)/min(a,b)+1e-12
print('20000 numerical exponential sensitivity checks (supplementary only).')
