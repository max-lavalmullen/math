"""Independent exact-arithmetic replay of the rigidity certificate.

The preceding checker reconstructs each structural and count-partition row
twice and checks the sharp certificate and finite-spike limit.  Here we
check BOTH matrix products, the actual normalized solution, every signed
coefficient bound, and the selected truncation multiplier. No optimizer,
floating-point decisions, or Lean-generated result is used.
"""
from pathlib import Path
from fractions import Fraction as Q
import json
import runpy

p=Path(__file__).parent
runpy.run_path(str(p/'verify42.py'))
d=json.loads((p/'cut-42.json').read_text())
s=json.loads((p/'inverse-42.json').read_text())
m=42;n=88
W=[-Q(t) for t in d['dual']]
assert all(w>=0 for w in W) and not any(map(Q,d['residual']))
support=[i for i,w in enumerate(W) if w]
assert support==s['support'] and len(support)==87
A=[[Q(v) for v in d['rows'][i]] for i in support]+[[Q(v) for v in d['eq']]]
I=[[Q(v) for v in r] for r in s['inverse']]
assert len(A)==len(I)==n and all(len(r)==n for r in A+I)
for left,right in [(I,A),(A,I)]:
    columns=list(zip(*right))
    sparse=[[(k,v) for k,v in enumerate(col) if v] for col in columns]
    for i,r in enumerate(left):
        for j,col in enumerate(sparse):
            assert sum(r[k]*v for k,v in col)==(i==j),(i,j)
zstar=[r[-1] for r in I]
assert zstar==list(map(Q,s['normalized_solution']))
rho=Q(45406349082953,45745262998392)
B,C,u=Q(1186328,1537897),Q(1814384,1537897),Q(628056,1537897)
xx=[Q(548262,1537897)]*11+[Q(558272,1537897)]*31
yy=[Q(79794,1537897)]*11+[Q(69784,1537897)]*31
assert zstar==[B,C,u]+xx+yy+[1-rho]
assert all(x+y==u for x,y in zip(xx,yy))
cs=[B-x for x in xx]
assert cs==[Q(638066,1537897)]*11+[u]*31
assert [B/u,C/u,cs[0]/u,cs[-1]/u]==[Q(17,9),Q(26,9),Q(2231,2196),Q(1)]
weights=[W[k] for k in support]
K=max(abs(I[i][j])/weights[j] for i in range(n) for j in range(n-1))
assert K==Q(s['sharp_inverse_bound']) and 217085<K<=217086
assert A[4][2]==-1 and A[4][3+2]==1 and A[4][45+2]==1 and sum(abs(t) for t in A[4])==3
w=weights[4]
assert w==Q(723198525079,1635393152192514) and Q(1,2262)<=w
assert 3*217086==651258
assert (u/2)/651258<1-rho
assert min(cs)==u
print('Checked 2 x 7744 exact inverse identities and 7656 signed coefficient inequalities.')
print('Unique normalized profile:',B,C,u,cs[0],cs[-1],1-rho)
print('Uniform inverse bound <=217086; selected truncation multiplier',w,'=>2262.')
