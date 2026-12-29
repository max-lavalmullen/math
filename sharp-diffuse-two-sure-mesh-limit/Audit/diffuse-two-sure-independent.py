"""Independent direct polynomial transform check of regime-2 certificate."""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
import sympy as S
p=Path(__file__).parent
d=json.loads((p/'diffuse-two-sure-regime2.json').read_text())
z,w=S.symbols('z w');t=(2+w*z*z)/(2+z*z);u=z*t;v=t*(1+z*z/2);delta=v-u
R=S.Rational(1,2)+v+(1-delta)**3/6
loss=(1-delta)**3/6-(1-t**3)/3+v*(1-t*t)/2-u*u*(1-t)/2
P=S.Poly(S.cancel(6*(S.Rational(1467,100000)*R-loss)*(1+z*z/2)**3),z,w)
C={tuple(map(int,k.split(','))):Q(v) for k,v in d['coefficients'].items()}
assert {(i,j):Q(c) for (i,j),c in P.terms()}==C
words={k for k,_ in d['certificates']}
def cover(k=''):
 if k in words:
  assert not any(x!=k and x.startswith(k) for x in words)
  return [k]
 assert any(x.startswith(k) for x in words)
 return cover(k+'0')+cover(k+'1')
assert set(cover())==words
n,m=d['degrees']
for word,expected in d['certificates']:
 a,b,c,e=Q(0),Q(1),Q(0),Q(1)
 for dep,bit in enumerate(word):
  if dep%2==0:
   mid=(a+b)/2
   if bit=='0':b=mid
   else:a=mid
  else:
   mid=(c+e)/2
   if bit=='0':e=mid
   else:c=mid
 # Independent direct substitution into monomial coefficients, then basis change.
 A={(i,j):sum(cc*comb(k,i)*comb(l,j)*a**(k-i)*(b-a)**i*c**(l-j)*(e-c)**j for (k,l),cc in C.items() if k>=i and l>=j) for i in range(n+1) for j in range(m+1)}
 B=[sum(A[k,l]*Q(comb(i,k),comb(n,k))*Q(comb(j,l),comb(m,l)) for k in range(i+1) for l in range(j+1)) for i in range(n+1) for j in range(m+1)]
 assert min(B)==Q(expected)>0,(word,min(B),expected)
print('Independent exact polynomial expansion, complete binary cover, and all 364 Bernstein coefficient signs verified')
