"""Independent exact arithmetic audits of the three-block theorem.

The algebraic identities and finite tests are supplemental; the Lean project
contains the proof over all real occupancies and all positive integer sizes.
"""
from fractions import Fraction as F
from itertools import product

A=F(49,324); B=F(23,324)
def P(x,y,z):
    return A*(x*x+y*y+z*z)+B*(x*y+y*z+z*x)-x*y*z

# Pointwise certificates, exact over a grid; verify the identities used in the proof.
grid=[F(i,40)-F(1,3) for i in range(41)]
n=0
for x,y,z in product(grid,repeat=3):
    assert P(x,y,z)>=0
    t=(x+y)/2
    assert P(x,y,z)-P(t,t,z)==(z+F(25,108))*(x-y)**2/4
    assert 4*A*P(t,t,z)==(2*A*z+2*B*t-t*t)**2+t*t*(3*t+1)*(50-81*t)/243
    assert P(t,t,z)-P(t,t,F(2,3))==(F(2,3)-z)*(t*t-2*B*t-A*(z+F(2,3)))
    assert P(t,t,F(2,3))==(2-3*t)*(285*t+98)/2916
    n+=1
assert P(F(11,21),-F(1,3),-F(1,3))==0
assert P(F(2,3),F(2,3),F(2,3))==0
print(n,"exact cubic pointwise and certificate-identity checks")

for k in range(1,1001):
    L=21*k
    w=F(49,54*L); b=F(7*(5*L+3),108*L*(2*L+3))
    c=F(7*L,54*(2*L+3));d=F(101*L-105,108*L)
    rows=[(18*k,0,0),(0,18*k,0),(0,0,18*k),(L,L,L),
          (7*k-1,)*3,(7*k,)*3]
    weights=[w/3]*3+[b,c,d]
    assert all(v>=0 for v in weights) and sum(weights)==1
    for i in range(3):
        assert sum(t*F(s[i],L) for t,s in zip(weights,rows))==F(1,3)
        assert sum(t*F(s[i]*(s[i]-1),L*(L-1)) for t,s in zip(weights,rows))==F(1,9)
        for j in range(i):
            assert sum(t*F(s[i]*s[j],L*L) for t,s in zip(weights,rows))==F(1,9)
    value=sum(t*(1-F((L-s[0])*(L-s[1])*(L-s[2]),L**3)) for t,s in zip(weights,rows))
    assert value==F(19,27)+F(49,486*L)-F(7,162*L*L)
    assert L*(value-F(19,27))==F(49,486)-F(7,162*L)
    for ell in range(max(1,L-20),L+1):
        scaled=ell*(value-F(19,27))
        assert F(49,486)-F(175,81*ell)<=scaled<=F(49,486)
print("1000 exact witness panels; all one-/two-bit moments and objective verified")
