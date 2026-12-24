"""Reconstruct the size-averaged recurrence LP using exact rational arithmetic."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
from sys import argv
for m in range(5,20):
    d=json.loads((Path(__file__).parent/f'certificate-{m}.json').read_text())
    assert d['m']==m
    cols=3+3*m
    B,C,mu=0,1,2
    X=lambda i:3+i
    Y=lambda i:3+m+i
    G=lambda r:3+2*m+r-1
    def vec(pairs):
        v=[Q(0)]*cols
        for i,q in pairs:v[i]+=Q(q)
        return v
    rows=[]
    for i in range(m):
        rows += [vec([(X(i),1),(Y(i),1),(mu,-1)]),
                 vec([(X(i),1),(mu,1),(B,-1)]),
                 vec([(X(i),2),(Y(i),1),(B,-1)]),
                 vec([(X(i),3),(Y(i),2),(C,-1)]),
                 vec([(B,1),(Y(i),1),(C,-1)])]
        if i+1<m:
            rows += [vec([(X(i),1),(X(i+1),-1)]),
                     vec([(Y(i+1),1),(Y(i),-1)])]
    v=[Q(0)]*m
    vv=[]
    for r in range(1,m+1):
        mass=[Q(comb(m-i-1,r-1),comb(m,r)) if m-i>=r else Q(0) for i in range(m)]
        assert sum(mass)==1
        v=[a+b for a,b in zip(v,mass)]
        vv.append(v.copy())
        rows += [vec([(G(r),1)]+[(X(i),-Q(1,m)) for i in range(m)]),
                 vec([(G(r),1)]+[(Y(i),-v[i]) for i in range(m)])]
    assert len(rows)==9*m-2
    assert rows==[list(map(Q,v)) for v in d['rows']]
    assert vv==[list(map(Q,v)) for v in d['vs']]
    N=(m+1)*(m+2)
    R=vec([(B,Q(1,2)),(C,Q(1,2))]+[(Y(i),sum(v[i] for v in vv)/N) for i in range(m)])
    D=vec([(G(r),Q(1,N)) for r in range(1,m+1)])
    assert R==list(map(Q,d['eq']))
    assert D==[-Q(a) for a in d['obj']]
    loss=-Q(d['ed'])
    W=[-Q(a) for a in d['dual']]
    assert all(w>=0 for w in W)
    residual=list(map(Q,d['residual']))
    assert all(a>=0 for a in residual)
    got=[sum(w*v[j] for w,v in zip(W,rows)) for j in range(cols)]
    assert got==[x-loss*y+a for x,y,a in zip(D,R,residual)]
    family=lambda j:Q(j*(2*m-j+1),(m+1)*((5*m+10)*j+4*m+6))
    j=max(range(1,m+1),key=family)
    assert loss==family(j)
    print(f'm={m:2}: retention {1-loss}, witness cutoff {j}, {sum(w!=0 for w in W)} nonzero weights; exact')
