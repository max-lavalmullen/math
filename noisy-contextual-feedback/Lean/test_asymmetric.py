from fractions import Fraction as F
from itertools import product
from math import floor
checks=0
for i in range(11):
  for j in range(11):
    a,b=F(i,10),F(j,10)
    if a+b<1:continue
    d=2*max(a,b)-1
    fp=[(0,0),(1,1),(a,1-b),(1-a,b)]
    D=[[max(abs(x-y),abs(z-w)) for y,w in fp] for x,z in fp]
    assert D[0][1]==1 and D[0][2]==a and D[0][3]==b and D[1][2]==b and D[1][3]==a and D[2][3]==d
    def score(u,v,w,z): return u*v+d*w*z+a*(u*w+v*z)+b*(u*z+v*w)
    def bal(n,t):
      u,v=(t+1)//2,t//2
      w,z=((n-t+1)//2,(n-t)//2)
      if a<b:w,z=z,w
      return score(u,v,w,z)
    c=a+b
    k=(d+(c-d)**2/(2*c-1-d))/4 if min(a,b)>0 else F(1,4)
    alpha=(c-d)/(2*c-1-d) if min(a,b)>0 else F(1)
    for n in range(2,21):
      peak=max(bal(n,t) for t in range(n+1))
      assert n*n*k >= peak
      assert n*n*k-peak <= 1
      assert 0<=alpha<=1
      for u in range(n+1):
        for v in range(n-u+1):
          for w in range(n-u-v+1):
            z=n-u-v-w
            s=score(u,v,w,z)
            assert s==sum([u*v*D[0][1],u*w*D[0][2],u*z*D[0][3],v*w*D[1][2],v*z*D[1][3],w*z*D[2][3]])
            assert s<=bal(n,u+v)
            checks+=1
print('Exact asymmetric count splits:',checks,'66 channels, N 2..20; balanced exact and continuous gap <=1')
