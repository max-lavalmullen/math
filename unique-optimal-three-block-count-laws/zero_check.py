"""Exact arithmetic supplementary checker for the all-size zero-set candidate."""
from itertools import combinations_with_replacement
from fractions import Fraction
import json
from pathlib import Path
import sympy as s
d=Path(__file__).resolve().parent
N=s.symbols('N', nonnegative=True)
large=json.loads((d/'polynomials.json').read_text())
for row in large:
 a,b,c,z,e=[sum(x*N**i for i,x in enumerate(v)) for v in row['dual']]
 p=s.Poly(s.expand(e*(row['m']-1+7*N)-(z-2*c)),N)
 assert min(p.all_coeffs())>0,row['h']
 zeros={'b0_end'}
 zeros|=[{'b0_center0','b2_center-1'},{'b0_center0','b1_center0'},{'b1_center0','b2_center0'}][row['r']]
 assert {k for k,v in row['checks'].items() if v[0]==0}==zeros
 assert all(not any(row['checks'][q]) for q in zeros)
 assert all(min(v)>=0 and v[0]>0 for k,v in row['checks'].items() if k not in zeros)
 assert row['j']>=row['m']-1
 print('large',row['h'],'strict signs and neutral-pair exclusion verified')
small=json.loads((d/'small_data.json').read_text())
out=[]
for row in small:
 L=row['L'];a,b,c,z,e=row['dual'];ks=set(sum([list(x) for x in row['counts']],[]))
 def P(v):i,j,k=v;return a+b*(i+j+k)+c*(i*i+j*j+k*k)+z*(i*j+j*k+k*i)-e*i*j*k
 roots={v for v in combinations_with_replacement(range(L+1),3) if P(v)==0}
 intended={tuple(sorted(v)) for v in row['counts']}
 if L==12:intended.add((0,0,9));ks.add(9)
 assert roots==intended,(L,roots,intended)
 assert 2*c-z+e*L>0 and all(2*c-z+e*k!=0 for k in ks)
 out.append(dict(L=L,roots=sorted(roots),allowed=sorted(ks)))
 print('small',L,'roots',sorted(roots))
vs=[(0,0,9),(0,0,10),(4,4,4),(3,4,4),(12,12,12)]
M=s.Matrix([[1,sum(v),sum(x*x for x in v),v[0]*v[1]+v[1]*v[2]+v[2]*v[0]] for v in vs]).T
w=M.gauss_jordan_solve(s.Matrix([1,12,56,48]))[0]
tau=next(iter(w.free_symbols))
assert w==s.Matrix([s.Rational(16,9)-136*tau,108*tau-s.Rational(4,3),s.Rational(29,9)-189*tau,216*tau-s.Rational(8,3),tau])
assert str(s.reduce_inequalities([v>=0 for v in w],tau))=='(1/81 <= tau0) & (tau0 <= 2/153)'
print('L=12 exceptional segment verified.',w)
assert json.loads((d/'small_zeros.json').read_text()) == json.loads(json.dumps(out))
print('All published exact zero-set certificates agree.')
