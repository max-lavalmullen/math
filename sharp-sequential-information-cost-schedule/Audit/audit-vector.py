from fractions import Fraction as F
from random import Random
from itertools import product
import numpy as np
from scipy.optimize import linprog
rng=Random(496)
def bound(d):return sum(max(0,1-v)*(v-u) for u,v in zip(d,d[1:]))/2
def robust_lp(n,p,m,c):
    # Full trajectories and prefix value variables. Nature minimizes the best
    # Bayesian stopping value; duality gives common randomized maxmin.
    paths=list(product(range(2),repeat=n+1));k=len(paths)
    nodes=[t for l in range(1,n+2) for t in product(range(2),repeat=l)]
    index={t:2*k+i for i,t in enumerate(nodes)};N=2*k+len(nodes)
    eq=[];rhs=[];ub=[];b=[]
    for s in range(2):
        a=np.zeros(N);a[s*k:(s+1)*k]=1;eq.append(a);rhs.append(float(p[s]))
        for t in range(n+1):
            a=np.zeros(N)
            for i,h in enumerate(paths):
                if h[t]==1:a[s*k+i]=1
            eq.append(a);rhs.append(float(m[s][t]))
    for node in nodes:
        t=len(node)-1
        for s in range(2):
            a=np.zeros(N)
            for i,h in enumerate(paths):
                if h[:t+1]==node:
                    a[i]=-float(c[t]);a[k+i]=-float(c[t]);a[s*k+i]+=1
            a[index[node]]=-1;ub.append(a);b.append(0)
        if t<n:
            a=np.zeros(N);a[index[node]]=-1
            for j in range(2):a[index[node+(j,)]]=1
            ub.append(a);b.append(0)
    obj=np.zeros(N)
    for j in range(2):obj[index[(j,)]]=1
    res=linprog(obj,A_ub=ub,b_ub=b,A_eq=eq,b_eq=rhs,bounds=[(0,None)]*(2*k)+[(None,None)]*len(nodes),method="highs")
    assert res.success,res.message
    return res.fun
for i in range(200):
    n=rng.randint(1,4);p=[F(rng.randint(0,20),20)];p.append(1-p[0])
    m=[[ps*F(rng.randint(0,20),20) for t in range(n+1)] for ps in p]
    d=[F(0)]+sorted(F(rng.randint(0,30),20) for t in range(n));c=[x/2 for x in d]
    baseline=max(sum(max(m[0][t],m[1][t]) if x else max(p[0]-m[0][t],p[1]-m[1][t]) for x in range(2))-c[t] for t in range(n+1))
    v=robust_lp(n,p,m,c)
    assert -1e-8<=v-float(baseline)<=float(bound(d))+1e-8,(n,p,m,c,v,baseline)
for i in range(1000):
    n=rng.randint(1,100);d=[F(0)]+sorted(F(rng.randint(0,200),100) for t in range(n))
    m=max(k for k,v in enumerate(d) if v<=1)
    probs=[1-d[m]]+[d[k]-d[k-1] for k in range(1,m+1)]
    assert sum(probs)==1 and min(probs)>=0
    v=1-sum(d[k]*probs[k]/2 for k in range(m+1))
    B=1-d[m]/2
    assert v-B==bound(d)
    assert bound(d)<=F(n,4*(n+1))
print('200 independent robust LPs; 1000 exact cost-vector sharp witness/general horizon checks passed')
