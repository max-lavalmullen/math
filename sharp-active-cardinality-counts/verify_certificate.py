"""Reconstruct every rational recurrence and verify the nonnegative dual.
Uses only Python's standard library; no floating-point LP optimizer."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
for m in (3,4):
    d=json.loads((Path(__file__).parent/f'certificate-{m}.json').read_text())
    N=1<<m; cols=2+2*m+N
    B,C,mu=0,1,2
    X=lambda i:3+i
    Y=lambda i:3+m+i
    G=lambda s:2+2*m+s
    ids=lambda s:[i for i in range(m) if s>>i&1]
    def vector(items):
        a=[Q(0)]*cols
        for i,z in items:a[i]+=Q(z)
        return a
    V={0:[Q(0)]*m};D={0:[Q(0)]*N};E={0:[Q(0)]*m}
    for s in range(1,N):
        ii=ids(s);r=len(ii)
        v=[sum((V[s^(1<<i)][j] for i in ii),Q(0))/r for j in range(m)]
        v[ii[0]]+=1;V[s]=v
        h=[sum((D[s^(1<<i)][j] for i in ii),Q(0))/r for j in range(N)]
        h[s]+=1;D[s]=h
        E[s]=[v[j]+sum((E[s^(1<<i)][j] for i in ii),Q(0))/r for j in range(m)]
    rows=[]
    for i in range(m):
        rows += [vector([(X(i),1),(Y(i),1),(mu,-1)]),
                 vector([(X(i),1),(mu,1),(B,-1)]),
                 vector([(X(i),2),(Y(i),1),(B,-1)]),
                 vector([(X(i),3),(Y(i),2),(C,-1)]),
                 vector([(B,1),(Y(i),1),(C,-1)])]
        if i+1<m:rows += [vector([(X(i),1),(X(i+1),-1)]),vector([(Y(i+1),1),(Y(i),-1)])]
    for s in range(1,N):
        ii=ids(s);r=len(ii)
        rows += [vector([(G(s),1)]+[(X(i),-Q(1,r)) for i in ii]),
                 vector([(G(s),1)]+[(Y(i),-z) for i,z in enumerate(V[s]) if z])]
    assert rows==[vector(a) for a in d['rows']]
    assert V=={int(k):list(map(Q,v)) for k,v in d['vs'].items()}
    assert all(D[N-1][s]==Q(1,comb(m,len(ids(s)))) for s in range(1,N))
    den=(m+1)*(m+2)
    loss=-Q(d['ed'])
    rv=vector([(B,Q(1,2)),(C,Q(1,2))]+[(Y(i),E[N-1][i]/den) for i in range(m)])
    dv=vector([(G(s),D[N-1][s]/den) for s in range(1,N)])
    assert rv==list(map(Q,d['eq']))
    assert dv==[-Q(z) for z in d['obj']]
    weights=[-Q(z) for z in d['dual']]
    assert all(w>=0 for w in weights)
    got=[sum((w*r[j] for w,r in zip(weights,rows)),Q(0)) for j in range(cols)]
    assert got==[x-loss*y for x,y in zip(dv,rv)]
    assert loss==Q(2*(2*m-2+1),(m+1)*((5*m+10)*2+4*m+6))
    print(f'm={m}: exact dual identity, sharp retention {1-loss}, {sum(w!=0 for w in weights)} nonzero weights')
