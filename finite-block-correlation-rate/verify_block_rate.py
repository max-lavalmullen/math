"""Independent exact finite tests of the inequalities in the Lean proof."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod
rng=Random(374)
n=0
for m in range(1,7):
    for l in range(1,6):
        for a in product(range(l+1),repeat=m):
            u=[F(x,l) for x in a];c=sum(u)/m
            val=1-prod(1-x for x in u)
            v=sum((x-c)**2 for x in u)
            assert 0<=val-(1-(1-c)**m)<=v/2
            # Explicit quadratic envelopes, at a few distinct target marginals.
            for p in (F(1,m),F(1,3),F(2,3)):
                g=1-(1-p)**m; slope=m*(1-p)**(m-1)
                hi=g+slope*(c-p)+v/2
                lo=g+slope*(c-p)-F(m*(m-1),2)*(c-p)**2
                assert lo<=val<=hi
            n+=1
print(n,"exact occupancy vectors; each product-spread and three two-sided quadratic envelopes checked")
# Verify the exact law moments and objective by exhaustive sets on small grids.
count=0
for m,l in [(1,3),(2,2),(2,3),(3,2),(3,3),(4,2)]:
    N=m*l
    p=F(1,m)
    vals=[]; law=[]
    for mask in range(1<<N):
        u=[F(sum((mask>>(i*l+j))&1 for j in range(l)),l) for i in range(m)]
        v=1-prod(1-x for x in u)
        direct=F(sum(any((mask>>(i*l+j[i]))&1 for i in range(m)) for j in product(range(l),repeat=m)),l**m)
        assert v==direct
        k=mask.bit_count()
        law.append(p**k*(1-p)**(N-k));vals.append(v)
        count+=1
    assert sum(law)==1
    assert sum(a*b for a,b in zip(law,vals))==1-(1-p)**m
    for i in range(m):
        mask=((1<<l)-1)<<(i*l)
        assert vals[mask]==1
print(count,"exhaustive feature-count/product-law checks; each full-block witness has value one")
