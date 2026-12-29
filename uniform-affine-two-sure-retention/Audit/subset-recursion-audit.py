"""Independent exact finite labelled-order audit of factorial suffix law.
Compare recursive Bellman values and full known-order permutations for
small panels, keep repeated affine sizes as separately labelled offers.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from math import factorial
from random import Random
rng=Random(462)
def subsets(S):
    S=tuple(S)
    for m in range(1<<len(S)):
        yield tuple(S[i] for i in range(len(S)) if m>>i&1)
def beta(k,j):return Q(factorial(k)*factorial(j),factorial(k+j+1))
checks=0
for n in range(0,8):
 for trial in range(15):
    a=tuple(Q(rng.randrange(0,13),rng.randrange(1,8)) for _ in range(n))
    u,v=sorted(Q(rng.randrange(0,21),rng.randrange(1,8)) for _ in range(2))
    S=tuple(range(n));s=sum(a,Q(0))
    def total(T):return sum((a[i] for i in T),Q(0))
    def stage(T,U,q):return total(T)-total(U)+max(q,total(U))
    def avg(T,f):return sum((beta(len(U),len(T)-len(U))*f(U) for U in subsets(T)),Q(0))
    def outer(T,f):return sum((beta(len(U)+1,len(T)-len(U))*f(U) for U in subsets(T)),Q(0))
    @lru_cache(None)
    def one(T,q):
        return avg(T,lambda U:stage(T,U,q))
    def hidden_outer(T,q,r):return max(q,one(T,r))
    def reveal_outer(T,q,r):return avg(T,lambda U:max(q,stage(T,U,r)))
    @lru_cache(None)
    def formula(T,hide):
        E=hidden_outer if hide else reveal_outer
        return total(T)/3+outer(T,lambda U:E(U,u,v)+E(U,v,u))
    @lru_cache(None)
    def raw(T,mask):
        if not T and not mask:return Q(0)
        values=[a[i]+raw(tuple(j for j in T if j!=i),mask) for i in T]
        if mask&1:values.append(max(u,raw(T,mask^1)))
        if mask&2:values.append(max(v,raw(T,mask^2)))
        return sum(values,Q(0))/len(values)
    assert raw(S,3)==formula(S,True)
    R=formula(S,False);H=formula(S,True)
    assert H>=v+s/2 and R>=H
    def gap(T):return reveal_outer(T,v,u)-hidden_outer(T,v,u)
    assert R-H==outer(S,gap)
    for T in subsets(S):
      t=total(T);d=v-u
      assert sum((beta(len(U),len(T)-len(U)) for U in subsets(T)),Q(0))==1
      assert avg(T,total)==t/2
      assert sum((2*beta(len(U)+1,len(T)-len(U)) for U in subsets(T)),Q(0))==1
      assert outer(T,total)==t/3
      assert reveal_outer(T,u,v)==hidden_outer(T,u,v)
      assert 2*gap(T)<=max(0,min(d,t-d,2*(v-t),v-t+max(0,d-t/2)))
      # generic suffix recurrence with a nonlinear test function, offset 0..2
      for k in range(3):
        def f(U):return total(U)**2+Q(len(U),7)
        def A(U):return sum((beta(len(W)+k,len(U)-len(W))*f(W) for W in subsets(U)),Q(0))
        assert (len(T)+k+1)*A(T)==f(T)+sum((A(tuple(j for j in T if j!=i)) for i in T),Q(0))
        checks+=1
    if n<=5:
      values=[]
      for p in permutations(range(n+2)):
        x=Q(0)
        for i in reversed(p):x=x+a[i] if i<n else max(x,u if i==n else v)
        values.append(x)
      assert R==sum(values,Q(0))/len(values)
      checks+=len(values)
print('120 labelled panels,',checks,'exact recurrence/permutation checks')
