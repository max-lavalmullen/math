"""Recompute both stopping values and the full repeated-family comparator
using exact fractions. Also validate the stored 384-state table by an
independent hypergeometric formula. No SciPy or floating point required."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
cert=json.loads((Path(__file__).parent/'certificate.json').read_text())
a,b=cert['high_count'],cert['low_count'];c,d,B,p=map(Q,(cert['high'],cert['low'],cert['B'],cert['p']))
assert (a,b,c,d,B,p)==(11,31,Q(127,125),Q(1),Q(17,9),Q(1,10000))
assert 0<d<=c<=B<=1/p
F=lambda t:1+(1-p)*t
assert F(d)>=B
H={};R={};HB={};RB={}
for i in range(a+1):
    for j in range(b+1):
        r=i+j;ft=F(max(c if i else Q(0),d if j else Q(0)))
        h=ft;v=max(B,ft)
        if i:h+=i*max(c,H[i-1,j]);v+=i*R[i-1,j]
        if j:h+=j*max(d,H[i,j-1]);v+=j*R[i,j-1]
        H[i,j]=h/(r+1);R[i,j]=v/(r+1)
        hh=F(B)+max(B,H[i,j]);rr=F(B)+R[i,j]
        if i:hh+=i*max(c,HB[i-1,j]);rr+=i*RB[i-1,j]
        if j:hh+=j*max(d,HB[i,j-1]);rr+=j*RB[i,j-1]
        HB[i,j]=hh/(r+2);RB[i,j]=rr/(r+2)
        assert [z[i,j] for z in (H,R,HB,RB)]==list(map(Q,cert['rows'][i][j]))
m=a+b
def countsum(r, f):
    return sum((Q(comb(a,i)*comb(b,r-i),comb(m,r))*f(i,r-i) for i in range(max(0,r-b),min(a,r)+1)),Q(0))
def V(i,j):
    r=i+j
    return r*(F(d)-B)+(r+1)*Q(i,i+1)*(F(c)-F(d))
def G(i,j):
    r=i+j
    return min(V(i,j),((B-c)*i+(B-d)*j)/r)
r2=(F(B)+B)/2+sum((countsum(r,V) for r in range(1,m+1)),Q(0))/((m+1)*(m+2))
h2=r2-sum((countsum(r,G) for r in range(1,m+1)),Q(0))/((m+1)*(m+2))
assert (h2,r2)==(HB[a,b],RB[a,b])==(Q(cert['H']),Q(cert['R']))
rep,j=max((Q(k*(2*m-k+1),(m+1)*((5*m+10)*k+4*m+6)),k) for k in range(m+1))
assert rep==Q(cert['repeated_loss']) and j==cert['repeated_j']
assert 0<r2 and h2<(1-rep)*r2
print('384 exact grouped states; independent hypergeometric evaluation agrees')
print('H =',h2,'R =',r2,'retention =',h2/r2)
print('maximum repeated loss =',rep,'at cutoff',j)
print('strict improvement over repeated family =',1-h2/r2-rep)
