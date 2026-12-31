from fractions import Fraction as F
from itertools import product
from math import comb
checks=0
for a in [F(i,20)for i in range(10,21)]:
    Q=((a,1-a),(1-a,a))
    labels=[(0,0),(1,1),(1,0),(0,1)]
    # Independently compute TV of actual post-feedback forward-message laws.
    P=[[sum(Q[b][y]*e[y]for y in range(2))for b in range(2)]for e in labels]
    d=[[max(abs(c-d)for c,d in zip(px,py))for py in P]for px in P]
    assert d==[[0,1,a,a],[1,0,a,a],[a,a,0,2*a-1],[a,a,2*a-1,0]]
    for N in range(2,26):
        top=-1;balanced=-1
        for u in range(N+1):
            for v in range(N-u+1):
                for w in range(N-u-v+1):
                    z=N-u-v-w; counts=[u,v,w,z]
                    actual=sum(counts[i]*counts[j]*d[i][j]for i in range(4)for j in range(i+1,4))
                    t=u+v; formula=u*v+(2*a-1)*w*z+a*t*(N-t)
                    sq=N*N*((2*a-1)/4+1/(8*a))-a/2*(t-F(N,1)/(2*a))**2-((u-v)**2+(2*a-1)*(w-z)**2)/4
                    assert actual==formula==sq
                    top=max(top,actual)
                    checks+=1
        for t in range(N+1):
            balanced=max(balanced,(t//2)*(t-t//2)+(2*a-1)*((N-t)//2)*(N-t-(N-t)//2)+a*t*(N-t))
        assert top==balanced
        # Exact nearest lattice on each parity.
        ct=F(N,1)/(2*a)
        candidates=[]
        for parity in (0,1):
            t=min(range(parity,N+1,2),key=lambda t:abs(t-ct))
            candidates.append((t//2)*(t-t//2)+(2*a-1)*((N-t)//2)*(N-t-(N-t)//2)+a*t*(N-t))
        assert max(candidates)==top
print('Exact count split/distance/square checks',checks)
print('11 channel parameters, 24 finite universe sizes, exact count-optimum and parity-nearest checks.')
