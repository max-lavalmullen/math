"""Reconstruct the size-averaged recurrence LP using exact rational arithmetic."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
from sys import argv
for m in range(20,38):
    d=json.loads((Path(__file__).parent/f'avg-{m}.json').read_text())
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
                 vec([(B,1),(Y(i),1),(C,-1)]),
                 vec([(B,1),(mu,-1),(X(i),2),(Y(i),2),(C,-1)])]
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
    assert len(rows)==10*m-2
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

# The count-partition cuts are independently evaluated by enumerating the
# hypergeometric sub-subset count; no optimizer or generated Lean table is used.
def cut_row(m,u,x_cells):
    v=m-u
    N=(m+1)*(m+2)
    xs=set(map(tuple,x_cells))
    assert all(0<=a<=u and 0<=b<=v and a+b for a,b in xs)
    x=[Q(0)]*m
    y=[Q(0)]*m
    for a in range(u+1):
        for b in range(v+1):
            r=a+b
            if not r:continue
            w=Q(comb(u,a)*comb(v,b),comb(m,r)*N)
            if (a,b) in xs:
                for i in range(m):x[i]+=w*(Q(a,r*u) if i<u else Q(b,r*v))
            else:
                for t in range(1,r+1):
                    for j in range(max(0,t-b),min(t,a)+1):
                        z=w*Q(comb(a,j)*comb(b,t-j),comb(r,t))
                        if j:
                            for i in range(u-j+1):
                                y[i]+=z*Q(comb(u-i-1,j-1),comb(u,j))
                        else:
                            for i in range(v-t+1):
                                y[u+i]+=z*Q(comb(v-i-1,t-1),comb(v,t))
    # A second, recursive/adjoint calculation must return the same y weights.
    beta={}
    for a in range(u,-1,-1):
        for b in range(v,-1,-1):
            r=a+b
            w=Q(comb(u,a)*comb(v,b),comb(m,r)*N) if r and (a,b) not in xs else Q(0)
            beta[a,b]=w+beta.get((a+1,b),0)*Q(a+1,r+1)+beta.get((a,b+1),0)*Q(b+1,r+1)
    yy=[Q(0)]*m
    for (a,b),z in beta.items():
        if a:
            for i in range(u-a+1):yy[i]+=z*Q(comb(u-i-1,a-1),comb(u,a))
        elif b:
            for i in range(v-b+1):yy[u+i]+=z*Q(comb(v-i-1,b-1),comb(v,b))
    assert yy==y
    return [Q(0)]*3+[-z for z in x+y]+[Q(1)]

for m in range(38,42):
    d=json.loads((Path(__file__).parent/f'cut-{m}.json').read_text())
    assert d['m']==m
    k=3+2*m+1
    B,C,mu=0,1,2
    D=k-1
    X=lambda i:3+i
    Y=lambda i:3+m+i
    def vec(pairs):
        v=[Q(0)]*k
        for i,z in pairs:v[i]+=Q(z)
        return v
    rows=[]
    for i in range(m):
        rows.extend([vec([(X(i),1),(Y(i),1),(mu,-1)]),
                     vec([(X(i),1),(mu,1),(B,-1)]),
                     vec([(X(i),2),(Y(i),1),(B,-1)]),
                     vec([(X(i),3),(Y(i),2),(C,-1)]),
                     vec([(B,1),(Y(i),1),(C,-1)]),
                     vec([(B,1),(mu,-1),(X(i),2),(Y(i),2),(C,-1)])])
        if i+1<m:
            rows.extend([vec([(X(i),1),(X(i+1),-1)]),vec([(Y(i+1),1),(Y(i),-1)])])
    N=(m+1)*(m+2)
    rows.append(vec([(D,1)]+[(X(i),-Q(1,N)) for i in range(m)]))
    rows.extend(cut_row(m,c['cut'],c['x_cells']) for c in d['cuts'])
    assert rows==[list(map(Q,v)) for v in d['rows']]
    R=vec([(B,Q(1,2)),(C,Q(1,2))]+[(Y(i),Q(1,(i+2)*(i+3))) for i in range(m)])
    # Independently calculate all revealed rank coefficients.
    assert all(sum(Q(m-t+1,N)*Q(comb(m-i-1,t-1),comb(m,t)) for t in range(1,m-i+1))==R[Y(i)] for i in range(m))
    assert R==list(map(Q,d['eq']))
    Dvec=vec([(D,1)])
    assert Dvec==[-Q(a) for a in d['obj']]
    loss=Q(d['loss'])
    W=[-Q(a) for a in d['dual']]
    residual=list(map(Q,d['residual']))
    assert all(w>=0 for w in W) and all(t>=0 for t in residual)
    got=[sum(w*v[j] for w,v in zip(W,rows)) for j in range(k)]
    assert got==[x-loss*y+a for x,y,a in zip(Dvec,R,residual)]
    family=lambda j:Q(j*(2*m-j+1),(m+1)*((5*m+10)*j+4*m+6))
    j=max(range(1,m+1),key=family)
    assert loss==family(j)
    print(f'm={m:2}: retention {1-loss}, witness cutoff {j}, {len(d["cuts"])} count cuts; independently exact')
