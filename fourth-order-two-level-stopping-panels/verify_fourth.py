"""Exact finite-population checks for the fourth-order witness.
No floating point and no reliance on the Lean implementation.
These checks supplement the formal proof, not replace it.
"""
from fractions import Fraction as F
from math import comb

def exact(m,t,a,q):
    G,V,LC,HC=map(F,[0,0,0,0])
    for r in range(1,m+1):
        for i in range(max(0,r-(m-a)), min(a,r)+1):
            prob=F(comb(a,i)*comb(m-a,r-i),comb(m,r))
            v=q*F((r+1)*i,t*(i+1))
            x=q-F(i,t*r)
            G+=prob*min(v,x)
            V+=prob*v
            if r<=t: LC+=prob*max(0,v-x)
            else: HC+=prob*max(0,x-v)
    return G,V,LC,HC

def miss(n,l,r):
    return F(comb(l,r),comb(n,r)) if r<=l else F(0)

cases=0
for m in range(4,21):
    for t in range(4,m+1):
        for a in range(1,m):
            q=F(m*m-1,m*m)
            g,V,lo,hi=exact(m,t,a,q)
            lowMiss=sum(miss(m+1,m-a,r+1) for r in range(1,t+1))
            allMiss=sum(miss(m+1,m-a,r+1) for r in range(1,m+1))
            assert lowMiss==F(m+2,a+2)*(1-miss(m+2,m-a,t+2))-1-F(m-a,m+1)
            assert allMiss==F(m+2,a+2)-1-F(m-a,m+1)
            assert g == q*F(t+3,2)-q*F(m+1,a+1)+q*F(m+1,t*(a+1))*lowMiss+(m-t)*(q-F(a,t*m))-lo-hi
            assert V == q*F(m*(m+3),2*t)-q*F(m*(m+1),t*(a+1))+q*F(m+1,t*(a+1))*allMiss
            assert 0<=lo<=q/t+F(a,m)
            cases+=1

# Fourth-order normalization, with rational inverse fourth roots.
normcases=0
for w in (2,3,4):
    u=F(1,w);m=w**4;q=1-u**8
    for t in (max(4,w*w//2),w*w,w*w+1):
        for a in (max(1,w**3//2),w**3,min(m-1,w**3+1)):
            v=t*u*u;h=a*u**3
            g,V,lo,hi=exact(m,t,a,q)
            D0=(1+u**4)*(1+2*u**4)
            lowMiss=F(m+2,a+2)*(1-miss(m+2,m-a,t+2))-1-F(m-a,m+1)
            allMiss=F(m+2,a+2)-1-F(m-a,m+1)
            L=u*lowMiss;M=u*allMiss
            g4=-u**4+v*u**6/2+3*q/2+(u*u+h*(-u**3+u**7+u**11))/(h*(h+u**3))+q*(1+u**4)*L/(v*(h+u**3))+h*u-lo-hi
            R4=-2*u**4+u**12/2-(3*u**6+3*u**10)/(2*v*D0)-q*(1+u**4)*u/(v*(h+u**3)*D0)+q*(1+u**4)*M*u**4/(v*(h+u**3)*D0)
            R=(1+q+1+q*(1+q))/2+V/F((m+1)*(m+2))
            assert u**4*g==1-v*u*u/2-(1/h+h/v)*u**3+g4*u**4
            assert R==F(5,2)+u*u/(2*v)+R4*u**4
            d4=R4+3*R+2*u**4*R
            assert D0*R==F(5,2)+u*u/(2*v)+d4*u**4
            assert F(m)*g/(F((m+1)*(m+2))*R)==u**4*g/(D0*R)
            normcases+=1
print(f"Passed {cases} exact finite-panel and {normcases} exact fourth-order normalization checks.")
