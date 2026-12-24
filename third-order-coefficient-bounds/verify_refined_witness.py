"""Independent exact tests for a sharper two-tier witness, not a proof."""
from fractions import Fraction as Q
from math import comb,isqrt,sqrt,log
from random import Random
rng=Random(361)
tested=0
for m in list(range(2,30))+[40,50,80,120]:
    for A in sorted({1,m//2,m-1,*[rng.randrange(1,m) for _ in range(2)]}):
        for t in sorted({1,m//2,max(1,isqrt(m)),m}):
            q=1-Q(1,m*m)
            g=Q(0)
            for r in range(1,m+1):
                mass=Q(0);first=Q(0);second=Q(0);square=Q(0);g_r=Q(0)
                for i in range(max(0,r-m+A),min(A,r)+1):
                    prob=Q(comb(A,i)*comb(m-A,r-i),comb(m,r))
                    mass+=prob
                    first+=prob/(i+1);second+=prob/((i+1)*(i+2));square+=prob/(i+1)**2
                    V=Q((r+1)*i,t*(i+1));x=q-Q(i,t*r)
                    g_r+=prob*min(q*V,x)
                    if r>t:
                        assert max(0,1-V)<=Q((r+1)**2,4*t*(r+1-t)*(i+1)**2)
                assert mass==1
                assert first<=Q(m+1,(A+1)*(r+1))
                assert second<=Q((m+1)*(m+2),(A+1)*(A+2)*(r+1)*(r+2))
                assert square<=2*second
                if r<=t:
                    assert g_r>=q*Q(r,t)-q*Q(m+1,t*(A+1))-Q(A,t*m)
                else:
                    assert g_r>=q-q*Q((m+1)*(m+2),2*t*(A+1)*(A+2)*(r+1-t))-Q(A,t*m)
                g+=g_r
            H=sum((Q(1,j) for j in range(2,m+2-t)),Q(0))
            T=q*(m-Q(t-1,2)-Q(m+1,A+1)-Q((m+1)*(m+2),2*t*(A+1)*(A+2))*H)-Q(A,t)
            assert g>=T
            tested+=1
print(tested,'exact grouped witness checks passed')
b=sqrt(.4);alpha=sqrt(b)
print('target refined witness rate', 4/(5*sqrt(b)))
for w in [10,100,1000,10000]:
    z=w*w;m=z*z;t=int(b*z);A=int(alpha*z*w);p=Q(1,m*m);q=1-p
    # Rational harmonic upper bound based on the number of binary blocks.
    H=(m+1-t).bit_length()
    T=q*(m-Q(t-1,2)-Q(m+1,A+1)-Q((m+1)*(m+2),2*t*(A+1)*(A+2))*H)-Q(A,t)
    C=Q(5,2)+Q(1,2*t);N=(m+1)*(m+2)
    L=m*T/(N*C)
    # Use high precision for subtraction.
    from decimal import Decimal as D, localcontext
    with localcontext() as ctx:
        ctx.prec=70
        v=D(w)*(D(z)*(D(2)/5-D(L.numerator)/D(L.denominator))-D(2)/5*(D(2)/5).sqrt())
        print('w',w,'upper coefficient bound',v)
