"""Independent forward raw-count computation of every multiblock cut.
Unlike the reverse adjoint generator, propagate unnormalized labelled
subset counts in the ascending recurrence only for the selected V cells."""
from fractions import Fraction as Q
from math import comb,prod
from itertools import product,groupby
from functools import lru_cache
from pathlib import Path
import json,sys
def raw_cut(m,bs,x_cells):
    N=(m+1)*(m+2);s=set(map(tuple,x_cells));offset=[sum(bs[:j]) for j in range(len(bs))]
    @lru_cache(None)
    def Vnum(k):
        r=sum(k)
        if not r:return (Q(0),)*m
        j=next(j for j,t in enumerate(k) if t)
        n,t=bs[j],k[j];rest=prod(comb(b,x) for b,x in zip(bs[j+1:],k[j+1:]))
        w=[Q(0)]*m
        for i in range(n-t+1):w[offset[j]+i]=Q(comb(n-i-1,t-1)*rest)
        for j,t in enumerate(k):
            if t:
                pred=list(k);pred[j]-=1
                coeff=Q(bs[j]-t+1,r)
                w=[a+coeff*b for a,b in zip(w,Vnum(tuple(pred)))]
        assert sum(w)==r*prod(comb(b,t) for b,t in zip(bs,k))
        return tuple(w)
    X=[Q(0)]*m;Y=[Q(0)]*m
    for k in product(*(range(b+1) for b in bs)):
        r=sum(k)
        if not r:continue
        den=comb(m,r)*N
        if k in s:
            # Number of subsets containing a specified label in this block.
            for j,(b,t) in enumerate(zip(bs,k)):
                if not t:continue
                num=comb(b-1,t-1)*prod(comb(a,u) for i,(a,u) in enumerate(zip(bs,k)) if i!=j)
                v=Q(num,den*r)
                for i in range(offset[j],offset[j]+b):X[i]+=v
        else:
            Y=[a+b/den for a,b in zip(Y,Vnum(k))]
    return [Q(0)]*3+[-z for z in X+Y]+[Q(1)]
def verify(m):
    d=json.load((Path(__file__).resolve().parent/f'certificate-{m}.json').open())
    k=4+2*m;B,C,mu=0,1,2;X=lambda i:3+i;Y=lambda i:3+m+i;D=k-1
    R=[Q(0)]*k;R[B]=R[C]=Q(1,2)
    for i in range(m):R[Y(i)]=Q(1,(i+2)*(i+3))
    def row(vals):
        a=[Q(0)]*k
        for j,v in vals:a[j]+=Q(v)
        return a
    A=[]
    for i in range(m):
        A.extend([row([(X(i),1),(Y(i),1),(mu,-1)]),row([(X(i),1),(mu,1),(B,-1)]),
                  row([(X(i),2),(Y(i),1),(B,-1)]),row([(X(i),3),(Y(i),2),(C,-1)]),
                  row([(B,1),(Y(i),1),(C,-1)]),row([(B,1),(mu,-1),(X(i),2),(Y(i),2),(C,-1)])])
        if i+1<m:A.extend([row([(X(i),1),(X(i+1),-1)]),row([(Y(i+1),1),(Y(i),-1)])])
    A.append(row([(D,1)]+[(X(i),-Q(1,(m+1)*(m+2))) for i in range(m)]))
    rows={i:r for i,r in enumerate(A)}
    for c in d['cuts']:
        rows[c['row']]=raw_cut(m,c['blocks'],c['x_cells'])
        print(m,c['blocks'],'raw-count recurrence checked',flush=True)
    a=[rows[i] for i in d['active_indices']]
    assert a==[list(map(Q,v)) for v in d['active_rows']]
    w=list(map(Q,d['dual']));loss=Q(d['loss']);assert all(t>=0 for t in w)
    p=list(map(Q,d['primal']));assert all(t>=0 for t in p)
    assert sum(x*y for x,y in zip(p,R))==1 and p[D]==loss
    assert all(sum(x*y for x,y in zip(p,r))<=0 for r in rows.values())
    assert [sum(t*r[i] for t,r in zip(w,a)) for i in range(k)]==[Q(i==D)-loss*R[i] for i in range(k)]
    assert any(v>0 and i<8*m-2 and i%8==0 for v,i in zip(w,d['active_indices']))
    # Independent exact grouped clipped-gap calculation for the affine witness.
    vals=[Q(v) for v,_ in d['levels']];sizes=[n for _,n in d['levels']];B0=Q(d['mean_normalized_high'])
    V={}
    totalV=Q(0);totalG=Q(0);N=(m+1)*(m+2)
    for state in product(*(range(n+1) for n in sizes)):
        r=sum(state)
        if not r:V[state]=Q(0);continue
        maxval=next(v for v,t in zip(vals,state) if t)
        z=1+maxval-B0
        for j,t in enumerate(state):
            if t:
                pred=list(state);pred[j]-=1;z+=Q(t,r)*V[tuple(pred)]
        V[state]=z
        weight=Q(prod(comb(n,t) for n,t in zip(sizes,state)),comb(m,r)*N)
        xx=B0-sum(t*v for t,v in zip(state,vals))/r
        totalV+=weight*z
        totalG+=weight*min(z,xx)
    rr=(1+2*B0)/2+totalV
    assert totalG/rr==loss,(m,float(totalG/rr),float(loss))
    # Reconstruct the grouped labelled stopping recurrence independently of the clipped-gap sum.
    H={};R0={};HB={};RB={}
    for state in product(*(range(n+1) for n in sizes)):
        r=sum(state);top=next((v for v,t in zip(vals,state) if t),Q(0));f=1+top
        h=f;re=max(B0,f)
        for j,t in enumerate(state):
            if t:
                pred=list(state);pred[j]-=1;pred=tuple(pred)
                h+=t*max(vals[j],H[pred]);re+=t*R0[pred]
        H[state]=h/(r+1);R0[state]=re/(r+1)
        h=1+B0+max(B0,H[state]);re=1+B0+R0[state]
        for j,t in enumerate(state):
            if t:
                pred=list(state);pred[j]-=1;pred=tuple(pred)
                h+=t*max(vals[j],HB[pred]);re+=t*RB[pred]
        HB[state]=h/(r+2);RB[state]=re/(r+2)
    end=tuple(sizes)
    assert len(H)==d['table_states'] and RB[end]>2 and HB[end]/RB[end]==1-loss
    assert RB[end]==rr and RB[end]-HB[end]==totalG
    # Compare exactly with the previous repeated-family envelope.
    repeated=max(Q(j*(2*m-j+1),(m+1)*((5*m+10)*j+4*m+6)) for j in range(1,m+1))
    assert loss>repeated
    print(m,'ALL EXACT: retention',1-loss,'profile',vals,sizes,'high',B0,flush=True)
if __name__=='__main__':
    for m in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(50,56)):verify(m)
