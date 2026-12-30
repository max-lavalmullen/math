from fractions import Fraction as F
from random import Random
from math import sqrt
r=Random(502)
row=lambda x,m,c,h,z:max(0,x-z-c*m,(1-h)*x-h*z-c*m)
gap=lambda x,y,m,c,h,d:row(x,m,c,h,x)+row(y,1-m,c,h,y)-row(x,m,c,h,x+d)-row(y,1-m,c,h,y-d)
n=0
for _ in range(100000):
 m=F(r.randrange(1,100),100);x=m*F(r.randrange(51),100);y=(1-m)*F(r.randrange(51),100)
 lo=max(-x,2*y-(1-m));hi=min(y,m-2*x)
 if lo>hi:continue
 d=lo+F(r.randrange(101),100)*(hi-lo)
 c=F(r.randrange(101),100);h=F(r.randrange(101),100);g=gap(x,y,m,c,h,d)
 assert float(g)<=(3-2*sqrt(2))/8+1e-14
 if 0<=h<=F(1,2) and d>=0:
    assert (1+m)*g<=h*(1-2*h)*m*(1-m)
 n+=1
# Clean exact rational witness
x,y,m,c,h,d=F(1,8),F(1,12),F(1,3),F(1,8),F(1,4),F(1,12)
assert gap(x,y,m,c,h,d)==F(1,48)
assert row(x,m,c,h,x+d)==row(y,1-m,c,h,y-d)==0
# Irrational extremum approximated from rational m, cost chosen exactly
m=F(414213562373095,10**15);d=m*(1-m)/(2*(1+m));x=(m-d)/2;y=d;c=d/(1-m);h=F(1,4)
assert gap(x,y,m,c,h,d)==d/4
assert row(x,m,c,h,x+d)==row(y,1-m,c,h,y-d)==0
assert abs(float(d/4)-(3-2*sqrt(2))/8)<1e-15
print(n,'exact rational comparisons; rational witness 1/48 and approximating sharp family verified')
