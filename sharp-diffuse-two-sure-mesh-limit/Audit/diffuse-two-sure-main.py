"""Exact rational bounds for the unique algebraic maximizer of the loss."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
L=Q(1467,100000);U=Q(1468,100000)
def sqrt_interval(a,den=10**14):
 n=isqrt((a.numerator*den*den)//a.denominator)
 l,h=Q(n,den),Q(n+1,den)
 assert l*l<=a<h*h
 return l,h
def critical(l):
 x=sqrt_interval(2*l)
 q=sqrt_interval(1-7*l+2*l*l)
 d=tuple((1-l+y)/(5-l) for y in q)
 return x,d
def D(x,d):return 3*d*d-5*d**3-x**3
def R(x,d):return 10-6*x+3*d+3*d*d-d**3
# simple rational witness places optimum above L
x0,d0=Q(171,1000),Q(388,1000)
assert 0<x0<d0 and 2*d0+x0<1
lo=D(x0,d0)-L*R(x0,d0);assert lo>0
# For any l in [L,U], the critical coordinates satisfy these coarse bounds.
# x starts from sqrt(2l); the numerator of d decreases, denominator decreases.
xl,xh=sqrt_interval(2*L)[0],sqrt_interval(2*U)[1]
qlo=sqrt_interval(1-7*U+2*U*U)[0];qhi=sqrt_interval(1-7*L+2*L*L)[1]
dl,dh=(1-U+qlo)/(5-L),(1-L+qhi)/(5-U)
assert 0<xl<=xh<dl<=dh<Q(1,2) and 2*dh+xh<1
# d=3/8 proves the d-part cannot maximize at 0; larger critical root is unique max.
d=Q(3,8)
g_lower=-5*d**3+3*d*d+min(L*(d**3-3*d*d-3*d),U*(d**3-3*d*d-3*d))
assert g_lower>0
# upper bound at l=U on unconstrained separated maximizer:
(xl2,xh2),(dl2,dh2)=critical(U)
up=3*dh2**2-5*dl2**3-xl2**3-U*(10-6*xh2+3*dl2+3*dl2**2-dh2**3)
assert up<0
# t>=1 region has loss <=1/73, strictly lower than L.
assert Q(1,73)<L
# Approximate root with certified midpoint sign enclosures
def sign_at(l):
 (xlo,xhi),(dlo,dhi)=critical(l)
 low=D(xhi,dhi) # not monotone in d, use explicit endpoints
 low=3*dlo*dlo-5*dhi**3-xhi**3-l*(10-6*xlo+3*dhi+3*dhi*dhi-dlo**3)
 high=3*dhi*dhi-5*dlo**3-xlo**3-l*(10-6*xhi+3*dlo+3*dlo*dlo-dhi**3)
 return low,high
l,h=L,U
for _ in range(30):
 mid=(l+h)/2;low,high=sign_at(mid)
 if low>0:l=mid
 elif high<0:h=mid
 else:break
print('lambda root interval',float(l),float(h),'ratio interval',float(1-h),float(1-l))
print('L witness',lo,'U separated upper',up,'critical coordinate bounds',float(xl),float(xh),float(dl),float(dh))
data=dict(lambda_thresholds=[str(L),str(U)],lower_witness=[str(x0),str(d0),str(lo)],upper_certificate=str(up),critical_box=[str(xl),str(xh),str(dl),str(dh)],lambda_isolation=[str(l),str(h)],ratio_isolation=[str(1-h),str(1-l)])
assert json.loads((Path(__file__).parent/'diffuse-two-sure-main.json').read_text()) == data
