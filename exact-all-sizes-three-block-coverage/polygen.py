import sympy as s,json
from pathlib import Path
N=s.symbols('N', nonnegative=True);q=s.symbols('q',real=True)
shifts=[s.Rational(-3,4),s.Rational(3,196),s.Rational(-18,49)]
def features(x):a,b,c=x;return [1,a+b+c,a*a+b*b+c*c,a*b+b*c+c*a]
def cramer(M,Y):
 M=s.Matrix(M);Y=s.Matrix(Y);D=s.expand(M.det());R=[]
 for i in range(M.cols):
  B=M.copy();B[:,i]=Y;R.append(s.expand(B.det()))
 if D.subs(N,0)<0:D=-D;R=[-x for x in R]
 return D,R
def coefs(x):
 vals=list(reversed(s.Poly(s.expand(x),N).all_coeffs()))
 assert all(y.is_Integer for y in vals),vals
 return [int(y) for y in vals]
def check(x):return min(coefs(x))>=0
def lean(x, v='n'):
 if x==0:return '0'
 coeff=coefs(x);t=[]
 for d,c in enumerate(coeff):
  if not c:continue
  t.append(('('+str(c)+')' if c<0 else str(c))+ ('' if d==0 else f'*{v}'+('' if d==1 else f'^{d}')))
 return ' + '.join(t)
out=[]
for h in range(21):
 l0=72+(h-72)%21;L=l0+21*N;r=h%3;m=(L-r)/3;j=int(s.floor(s.Rational(6*l0,7)+shifts[r]+s.Rational(1,2)))+18*N
 C,D=[((m-1,m,m),(m,m,m)),((m,m,m),(m+1,m,m)),((m+1,m,m),(m+1,m+1,m))][r]
 rows=[(j,0,0),(L,L,L),C,D]
 M=s.Matrix([features(x) for x in rows]);E,R=cramer(M,[s.prod(x) for x in rows]);a,b,c,d=R
 assert s.expand(M.det()-E)==0
 assert coefs(E)[0]>0
 # Expected S=L, D=(L²+2L)/3, C=L²/3; multiply by 3
 W,weights=cramer(M.T,[3,3*L,L*L+2*L,L*L]);assert all(check(x) for x in [W,*weights])
 def poly(i,j,k):return a+b*(i+j+k)+c*(i*i+j*j+k*k)+d*(i*j+j*k+k*i)-E*i*j*k
 checks={'e_pos':E,'c_nonneg':c,'spread_neg':d-2*c,'full_concave':E*L-2*c-d,'active_left':poly(0,0,j-1),'active_right':poly(0,0,j+1),'mixed_value':poly(0,L,0),'mixed_slope':s.diff(poly(0,L,q),q).subs(q,0),'full_slope':-s.diff(poly(L,L,q),q).subs(q,L)}
 for e in range(3):
  f=s.expand(poly(*([q+1]*e+[q]*(3-e))));delta=s.expand(f.subs(q,q+1)-f)
  checks[f'b{e}_low_slope']=-delta.subs(q,m-2)
  checks[f'b{e}_delta_inc']=s.diff(delta,q).subs(q,m-2)
  checks[f'b{e}_high_slope']=delta.subs(q,m+1)
  for off in [-1,0,1]:checks[f'b{e}_center{off}']=f.subs(q,m+off)
  checks[f'b{e}_end']=f.subs(q,L if e==0 else L-1)
 # zero residual at all four
 assert all(s.expand(poly(*x))==0 for x in rows)
 # weights scaled 3*W, check expectations
 assert s.expand(sum(weights)-3*W)==0
 assert all(s.expand(x)==0 for x in (M.T*s.Matrix(weights)-W*s.Matrix([3,3*L,L*L+2*L,L*L])))
 assert all(coefs(checks[key])[0]>0 for key in ["e_pos","spread_neg"])
 assert all(check(x) for x in checks.values()),(h,[k for k,v in checks.items() if not check(v)])
 out.append(dict(h=h,L=l0,j=int(j.subs(N,0)),m=int(m.subs(N,0)),r=r,dual=[coefs(x) for x in [a,b,c,d,E]],primal=[coefs(x) for x in [*weights,3*W]],checks={k:coefs(v) for k,v in checks.items()}))
 print(h,l0,'max deg',max(len(coefs(x))-1 for x in [a,b,c,d,E,*weights,W]),'ok',flush=True)
assert json.loads(Path(__file__).with_name('polynomials.json').read_text()) == out
print('All 21 exact polynomial certificates match the published data.')
