"""Supplementary exact checks of fourth-order cancellation and slack decomposition.
The quantified theorems are proved by Lean, not by these examples."""
from fractions import Fraction as F
import sympy as sp

u,v,h,b,a,g4,d4=sp.symbols('u v h b a g4 d4', nonzero=True)
G=1-v*u**2/2-u**3/h+g4*u**4
D=sp.Rational(5,2)+u**2/(2*v)+sp.Rational(5,2)*h/v*u**3+d4*u**4
T=2*b*u**2/5+4*u**3/(5*a)
x=(v-b)/u
K=-h**2/(2*v*b**2)+sp.Rational(2,5)*d4-g4-b/(5*v)-2*u/(5*a*v)-T*d4-(2*b*u/5+4*u**2/(5*a))*5*h/(2*v)
expr=sp.cancel(((sp.Rational(2,5)-T)*D-G)/u**4-((x-h/b)**2/(2*v)+(h-a)**2/(b*h*u)+K))
num,den=sp.fraction(expr)
ideal=sp.groebner([5*b**2-2,a**2-b],a,b,u,v,h,g4,d4,domain=sp.QQ)
assert ideal.reduce(num)[1]==0
print('Exact completed-square cancellation verified modulo b^2=2/5 and a^2=b.')

count=0
for m in range(2,48):
    N=(m+1)*(m+2)
    for t in range(1,m+1):
        p=F(1,t); tau=p*t-1
        V=[p*r for r in range(1,m+1)]
        g=[min(F(1),r) for r in V]
        for k in (1,3,7):
            d=F(k,2); Y=F(1,m+k); a0=F(1,100*m); e=F(k,90*m)
            q=F(3,2)*a0/d+e/(4*d)+F(k,3*m*m)
            B=d*(F(5,2)+F(5,2)*Y+q)
            R=B+d*sum(V)/N
            Hp=R-d*sum(g)/N
            H=Hp+d*sum(g)/(N*(k+1))
            z=m*(1-H/R); W=R/d
            Gstar=sum(g)+F(1,k+3)
            Dstar=N*(F(5,2)+F(5,2)*Y)+m*(m+1)*p/2-m*tau
            sg=Gstar-sum(g); sr=(N*W-Dstar)/m; ss=sum(g)-z*N*W/m
            G=Gstar/m; D=Dstar/(m*m)
            assert m*(G-z*D)==sg+ss+z*sr
            assert sr==N*q/m+(sum(V)-(m*(m+1)*p/2-m*tau))/m
            assert ss==N*(H-Hp)/d
            assert 0<=m*q<=sr and 0<=m*a0/d<=F(2,3)*sr
            assert 0<=m*e/d<=4*sr and 0<=m*m*(H-Hp)/d<=ss
            count+=1
print(f'{count} exact finite residual/physical-bound cases verified.')
