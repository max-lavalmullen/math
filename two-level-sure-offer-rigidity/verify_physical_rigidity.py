"""Supplementary exact finite checks; the asymptotic statements are proved in Lean."""
from fractions import Fraction as F
from random import Random
r=Random(373)
for _ in range(5000):
    M=F(r.randrange(1,100),r.randrange(1,100)); E=F(r.randrange(0,100),r.randrange(1,100))
    K=M+E*F(r.randrange(0,101),100)
    s=M*F(r.randrange(0,101),100); a=s+min(K-s,E)*F(r.randrange(0,101),100)
    assert abs(a/K-s/M)<=E/M
print("5000 exact normalized physical perturbation checks")
for _ in range(1000):
    m=r.randrange(1,100)
    z=[F(r.randrange(0,101),100) for _ in range(m)]
    e=F(r.randrange(0,20),100)
    w=[max(F(0),min(F(1),x+F(r.randrange(-100,101),100)*e)) for x in z]
    assert max(abs(x-y) for x,y in zip(z,w))<=e
    assert abs(sum(z)-sum(w))<=m*e
    delta=e+F(1,100); theta=F(r.randrange(1,100),100)
    assert sum(x>theta+delta for x in z)<=sum(x>theta for x in w)<=sum(x>theta-delta for x in z)
print("1000 exact vector mean and level-count transport checks")
