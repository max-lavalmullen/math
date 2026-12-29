"""Independent symbolic expansion of the floor-dependent finite polynomials."""
import sympy as s
k,x,d,a,b,c=s.symbols('k x d a b c')
def A(y,f):
 n=k*(1-y)+f
 return n*(n+1)*(n+2)/6-f*n*(n+1)/2
p=2*k*d-b;n=k-p
B=n*(n+1)*(2*n+1)/12+(p+1-b)*n*(n+1)/4-b*(p+1)*n/2
D=s.expand(A(d,a)-B-A(1-x,c))
R=s.expand((k+1)*(k+2)*k*(s.Rational(3,2)-x+d)+A(d,a))
expectD=[-(2*a**3-2*a+b**3-3*b**2+2*b-2*c**3+2*c)/6,
 (3*a**2*d-3*a**2-3*a*d+3*a+3*b**2*d-3*b*d+3*c**2*x-3*c*x+2*d-2*x)/6,
 (d-d**2-x**2)/2,(3*d**2-5*d**3-x**3)/6]
expectR=[-a*(a-1)*(a+1)/3,
 -(-3*a**2*d+3*a**2+3*a*d-3*a-10*d+12*x-20)/6,
 (d**2+4*d-6*x+10)/2,(10-6*x+3*d+3*d**2-d**3)/6]
assert s.expand(D-s.Add(*[k**i*v for i,v in enumerate(expectD)]))==0
assert s.expand(R-s.Add(*[k**i*v for i,v in enumerate(expectR)]))==0
print('All eight exact polynomial coefficients verified independently.')
