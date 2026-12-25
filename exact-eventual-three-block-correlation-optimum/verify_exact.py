from fractions import Fraction as F
from math import lcm,prod
from itertools import combinations_with_replacement
A=F(49,324);B=F(23,324)
SHIFT=[F(-3,4),F(3,196),F(-18,49)]
def gauss(M,y):
    a=[[F(v) for v in row]+[F(z)] for row,z in zip(M,y)]
    for j in range(len(a)):
        k=next((k for k in range(j,len(a)) if a[k][j]),None)
        if k is None:return None
        a[k],a[j]=a[j],a[k]
        d=a[j][j];a[j]=[v/d for v in a[j]]
        for k in range(len(a)):
            if k!=j:
                d=a[k][j]
                a[k]=[u-d*v for u,v in zip(a[k],a[j])]
    return [row[-1] for row in a]
def features(x):return [1,sum(x),sum(v*v for v in x),sum(x[i]*x[j] for i in range(3) for j in range(i))]
def polynomial(x):
    _,s,sq,cross=features(x)
    return A*sq+B*cross-prod(x)
fail=[];tot=0
offset=[17,19,19,20,21,22,22,24,24,25,27,27,28,29,30,30,32,32,33,34,35]
for u,b in enumerate(offset):
    r=u%3
    delta=F(b-18)-F(6*u,7)
    assert abs(delta-SHIFT[r]) < F(1,2)
assert min(F(1,2)-abs(F(b-18)-F(6*u,7)-SHIFT[u%3]) for u,b in enumerate(offset))==F(1,98)
extras=[]
for L in range(3,121):
    r=L%3;n=L//3
    k=int(F(6*L,7)+SHIFT[r]+F(1,2))
    C,D=[((n-1,n,n),(n,n,n)),((n,n,n),(n+1,n,n)),((n+1,n,n),(n+1,n+1,n))][r]
    rows=[(k,0,0),(L,L,L),C,D]
    if not 0<=k<=L:continue
    X=[tuple(F(3*z-L,3*L) for z in row) for row in rows]
    sol=gauss([features(x) for x in X],[polynomial(x) for x in X])
    if sol is None:fail.append((L,'singular'));continue
    # Independently compare scaled Cramer formulas in the article.
    if L>=21:
        t=F(1,L);a=F(k,L);delta=k-F(6*L,7)
        KC,KD=[tuple(v/t for v in x) for x in X[2:]]
        _,_,DC,CC=features(KC);_,_,DD,CD=features(KD)
        QC=A*DC+B*CC;QD=A*DD+B*CD
        k0=QD-t*prod(KD);kg=-t*DD;kh=-t*CD
        s0=QD-QC+t*(prod(KC)-prod(KD));sg=t*(DC-DD);sh=t*(CC-CD)
        B0=t*k0+2*s0;Bg=t*kg+2*sg+F(4,3);Bh=t*kh+2*sh+F(4,3)
        A0=t*k0+(a-1)*s0-A*delta**2*t
        Ag=t*kg+(a-1)*sg+(a-F(1,3))**2+F(2,9)
        Ah=t*kh+(a-1)*sh+F(1,3)-F(2,3)*a
        det=Bg*Ah-Bh*Ag
        g=(-B0*Ah+Bh*A0)/det;h=(-Bg*A0+B0*Ag)/det
        K=k0+kg*g+kh*h;S=s0+sg*g+sh*h
        assert sol==[t*t*K,t*S,t*g,t*h]
    # exact residual coefficients in integer X=3count-L.
    c=[-sol[0],-sol[1]/(3*L),(A-sol[2])/(9*L*L),(B-sol[3])/(9*L*L),-F(1,27*L**3)]
    d=lcm(*(q.denominator for q in c));c=list(map(lambda q:int(q*d),c))
    W=gauss(list(map(list,zip(*[features(x) for x in X]))),[1,0,F(2,3*L),0])
    if W is None or min(W)<0:fail.append((L,'negative primal'));continue
    mn=0;arg=None;zeros=[]
    for i,j,k2 in combinations_with_replacement(range(L+1),3):
        x,y,z=3*i-L,3*j-L,3*k2-L
        v=c[0]+c[1]*(x+y+z)+c[2]*(x*x+y*y+z*z)+c[3]*(x*y+y*z+z*x)+c[4]*x*y*z
        tot+=1
        if v<mn:mn,arg=v,(i,j,k2)
        if v==0:zeros.append((i,j,k2))
    if mn<0:fail.append((L,'negative dual',arg))
    else:
        want={tuple(sorted(row)) for row in rows}
        assert want.issubset(zeros)
        if set(zeros)!=want: extras.append((L,sorted(set(zeros)-want)))
print(tot,'integer points; failed',fail)

assert [l for l,*_ in fail]==[3,5,6,8,29,50,71]
assert tot==9381132
assert extras==[(12,[(0,0,9)])]
print('All 21 strict margins and exact Cramer identities pass; extra zeros:',extras)
