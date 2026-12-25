"""Supplementary exact finite checks; the asymptotic theorem is proved in Lean."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
rng=Random(372)
def miss(l,m,r):
    return F(comb(l,r),comb(m,r))
def layer_max(z,r):
    levels=sorted({F(0),*z})
    m=len(z)
    return sum((b-a)*(1-miss(sum(x<=a for x in z),m,r)) for a,b in zip(levels,levels[1:]))
nc=0
for m in range(1,31):
    for l in range(m+1):
        for r in range(m):
            d=F(l,m)**r-miss(l,m,r)
            assert 0<=d<=F(m-l,m)*F(r*r,m-r)
            nc+=1
print(nc,"exact hypergeometric replacement checks")
nl=nb=nv=0
for m in range(2,11):
    for _ in range(30):
        z=[F(rng.randrange(0,21),20) for _ in range(m-1)]+[F(1)]
        theta=F(rng.randrange(1,19),20)
        eta=theta+(1-theta)*F(rng.randrange(1,10),10)
        low=[min(x,theta) for x in z];high=[max(0,x-theta) for x in z]
        q=sum(x>theta for x in z)
        for r in range(1,m+1):
            direct=sum(max(z[i] for i in S) for S in combinations(range(m),r))/comb(m,r)
            assert direct==layer_max(z,r)==layer_max(low,r)+layer_max(high,r)
            nl+=1
        for vec, lower in [(low,True),(high,False)]:
            levels=sorted({F(0),*vec})
            for a,b in zip(levels,levels[1:]):
                assert (sum(x>a for x in vec)>=q) if lower else (sum(x>a for x in vec)<=q)
        assert sum(abs(x-int(x>theta)) for x in z)<=sum(z)+q-2*eta*sum(x>eta for x in z)
        nb+=1
        r=rng.randrange(1,m)
        levels=sorted({F(0),*z})
        w=[b-a for a,b in zip(levels,levels[1:])]
        B=[F(sum(x<=a for x in z),m)**r for a in levels[:-1]]
        c=F(rng.randrange(0,21),20);eps=F(rng.randrange(1,21),20)
        first=sum(a*b for a,b in zip(w,B));second=sum(a*b*b for a,b in zip(w,B))
        assert sum(a for a,b in zip(w,B) if abs(b-c)>=eps)*eps*eps<=second-2*c*first+c*c
        nv+=1
print(nl,"exact subset-maximum/layer-split checks;",nb,"binary loss checks;",nv,"weighted two-moment variance checks")
