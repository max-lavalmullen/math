"""Supplementary exact finite-population checks, not the formal proof."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations
from math import comb

def avgmax(xs,r):
    return sum((max(s, default=F(0)) for s in combinations(xs,r)),F(0))/comb(len(xs),r)

cases=0
for m in range(2,8):
    for xs in combinations_with_replacement(map(F,range(4)),m):
        if not xs[-1]: continue
        Y=sum(xs)/m
        for t in range(2,m+1):
            P=avgmax(xs,t)
            n=t//2
            for j in range(m):
                err=F(j*(j-1),2*n*n)+F(j*j,m-j)
                assert avgmax(xs,j)<=P*(1-(1-Y/P)**j+err)
                cases+=1
                for baseline in (F(1,2),F(2)):
                    z=[max(F(0),x-baseline) for x in xs]
                    Pc=avgmax(z,t)
                    if not Pc:continue
                    Yc=sum(z)/m
                    M=max(xs)
                    p=avgmax(xs,t)
                    if j:
                        assert p-avgmax(xs,j)>=Pc*(1-Yc/Pc)**j-baseline/(1+t*Yc/M)-Pc*err
                        cases+=1
tri=0
for m in range(1,20):
    for p in (F(1,7),F(5,13),F(1),F(3,2)):
        for q in range(2*m+1):
            A=p*q/2
            assert sum(max(F(0),A-p*r) for r in range(1,m+1))>=A*A/(2*p)-A/2
            tri+=1
print(f'{cases} exact layer and centered-rank checks; {tri} exact triangle checks')
