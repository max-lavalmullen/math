from fractions import Fraction as F
from random import Random
r=Random(493)
def marginal(n,p):
 z=[r.randint(0,10) for _ in range(n)]
 if not sum(z):z[0]=1
 return [p*F(t,sum(z)) for t in z]
def product(a,b):
 d=sum(a)
 assert d==sum(b)
 return [[x*y/d if d else 0 for y in b] for x in a]
def couple(a0,a1,b0,b1):
 d=[min(a,b) for a,b in zip(a0,a1)]
 e=[min(a,b) for a,b in zip(b0,b1)]
 if sum(d)>sum(e):
  return [[[j[y][x] for y in range(len(b0))] for x in range(len(a0))] for j in couple(b0,b1,a0,a1)]
 e=[x*sum(d)/sum(e) if sum(e) else 0 for x in e]
 k=product(d,e)
 result=[]
 for a,b in ((a0,b0),(a1,b1)):
  q=product([x-y for x,y in zip(a,d)],[x-y for x,y in zip(b,e)])
  result.append([[x+y for x,y in zip(u,v)] for u,v in zip(k,q)])
 return result
def bayes(a,b):return sum(map(max,zip(a,b)))
def test(a0,a1,b0,b1,c):
 j0,j1=couple(a0,a1,b0,b1)
 for j,a,b in ((j0,a0,b0),(j1,a1,b1)):
  assert all(v>=0 for row in j for v in row)
  assert [sum(row) for row in j]==a
  assert [sum(col) for col in zip(*j)]==b
 vx=bayes(a0,a1);vy=bayes(b0,b1)
 assert sum(bayes(u,v) for u,v in zip(j0,j1))==max(vx,vy)
 dyn=sum(max(max(a,b),bayes(u,v)-c*(a+b)) for a,b,u,v in zip(a0,a1,j0,j1))
 gap=dyn-max(vx,vy-c)
 assert gap<=max(0,c*(1-2*c))
 return gap
for i in range(1000):
 p=F(r.randrange(21),20);n=r.randrange(1,11);m=r.randrange(1,11)
 test(marginal(n,p),marginal(n,1-p),marginal(m,p),marginal(m,1-p),F(r.randrange(41),40))
for i in range(101):
 c=F(i,200)
 gap=test([c,1-2*c],[c,0],[1-c,0],[0,c],c)
 assert gap==c*(1-2*c)
print("1000 exact rational joint constructions and cost upper checks, including zero masses; 101 exact sharp cost cases.")
