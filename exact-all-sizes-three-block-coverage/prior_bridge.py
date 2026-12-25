import sympy as s,json
from pathlib import Path
N=s.symbols('N',nonnegative=True);p=s.Rational(1,3)
A=s.Rational(49,324);B=s.Rational(23,324)
def f(cs):return sum(c*N**i for i,c in enumerate(cs))
def feat(x):a,b,c=x;return [1,a+b+c,a*a+b*b+c*c,a*b+b*c+c*a]
for row in json.loads(Path(__file__).with_name('polynomials.json').read_text()):
 L=row['L']+21*N;j=row['j']+18*N;t=1/L;delta=j-s.Rational(6,7)*L;a=j/L;r=row['r']
 X,Y=[((-1,0,0),(0,0,0)),((-p,-p,-p),(2*p,-p,-p)),((p,-2*p,-2*p),(p,p,-2*p))][r]
 _,_,DC,CC=feat(X);_,_,DD,CD=feat(Y);QC=A*DC+B*CC;QD=A*DD+B*CD
 k0=QD-t*s.prod(Y);kg=-t*DD;kh=-t*CD
 s0=QD-QC+t*(s.prod(X)-s.prod(Y));sg=t*(DC-DD);sh=t*(CC-CD)
 B0=t*k0+2*s0;Bg=t*kg+2*sg+4*p;Bh=t*kh+2*sh+4*p
 A0=t*k0+(a-1)*s0-A*delta**2*t
 Ag=t*kg+(a-1)*sg+(a-p)**2+2*p*p
 Ah=t*kh+(a-1)*sh+p-2*a/3
 det=s.cancel(Bg*Ah-Bh*Ag)
 g=s.cancel((-B0*Ah+Bh*A0)/det);hh=s.cancel((-Bg*A0+B0*Ag)/det)
 k=s.cancel(k0+kg*g+kh*hh)
 aa,bb,cc,dd,e=map(f,row['dual'])
 assert s.cancel(det+e/L**4)==0
 V=s.Rational(19,27)+s.Rational(49,486)*t-t*t*(k+s.Rational(2,3)*g)
 W=s.Rational(2,3)+(aa+bb*L+cc*(L*L+2*L)/3+dd*L*L/3)/(e*L**3)
 assert s.cancel(V-W)==0
 print(row['h'],'det relation and rational formula identity exact',flush=True)
