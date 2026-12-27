"""Reconstruct vertices from five moment constraints (not trajectory data).
Verify printed constants, exact Lean arrays, and all equality certificates
using elementary Fraction Gaussian elimination. No LP or numerical oracle."""
from fractions import Fraction as F
from pathlib import Path
import itertools,json,re
root=Path(__file__).resolve().parent;base=root.parent/'Lean/MathProofs'
C=json.load(open(root/'w425-simplex-certificates.json'))
D={x['cell']:x for x in json.load(open(root/'w429-all-simplex-metrics.json'))}
Y={x['cell']:x for x in json.load(open(root/'w429-all-simplex-duals.json'))}
P=list(itertools.combinations_with_replacement(range(4),3))
phi=[(1,x+y+z,x*x+y*y+z*z,x*y+y*z+z*x,x*y*z) for x,y,z in P]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def mat(s):return [[phi[i][j] for i in s] for j in range(5)]
def rref(A):
 A=[list(map(F,row)) for row in A];n=len(A);m=len(A[0]) if n else 0;k=0;inds=[]
 for j in range(m):
  r=next((r for r in range(k,n) if A[r][j]),None)
  if r is None:continue
  A[k],A[r]=A[r],A[k];q=A[k][j];A[k]=[x/q for x in A[k]]
  for r in range(n):
   if r!=k:
    q=A[r][j];A[r]=[x-q*y for x,y in zip(A[r],A[k])]
  inds.append(j);k+=1
  if k==n:break
 return A,inds
def solve(s,b):
 A,p=rref([row+[v] for row,v in zip(mat(s),b)])
 assert p==list(range(5)),(s,p)
 z=[F(0)]*20
 for i,j in enumerate(s):z[j]=A[i][-1]
 return z
def target(g):return [F(1),F(3),F(5),F(3),F(1,3)+g]
def scale(d,g):return F(d['scale_slope'])*g+F(d['scale_intercept'])
def getvec(s,name,n,width):
 line=next(l for l in s.splitlines() if l.startswith('def '+name+':'))
 a=[F(x) for x in re.findall(r'\((-?\d+(?:/\d+)?):ℚ\)',line)]
 assert len(a)==n*width,(name,len(a),n*width)
 return [a[i:i+width] for i in range(0,len(a),width)]
def integer_def(s,name,pattern):
 line=next(l for l in s.splitlines() if l.startswith('def '+name+':'))
 m=re.search(pattern,line);assert m,(name,line)
 return list(map(int,m[1].split(',')))
def finset(s,name):
 return set(integer_def(s,name,r':=\{([^}]+)\}'))
def diff(x,y):return [a-b for a,b in zip(x,y)]
def tv(x,y):return sum(map(abs,diff(x,y)))/2
label=lambda x:''.join(map(str,P[x]))
cnt=dict(vertices=0,endpoint_moments=0,affine_identity=0,pairs=0,homothety=0,dual_checks=0,sharp_witnesses=0)
out=[]
source_checks=dict(private_cells=0,metric_cells=0)
for k,d in enumerate(C):
 p=d['pivots'];c=d['complement'];W=list(map(F,d['private_coeffs']));S=sorted(p+c);n=len(p)
 assert len(c)==4 and len(set(S))==n+4 and len(rref(mat(c))[1])==4
 y=list(map(F,d['normalizer']))
 assert [dot(y,phi[i]) for i in c]==[0]*4
 assert [dot(y,phi[i]) for i in p]==W and all(w>0 for w in W)
 L=F(d.get('lo',d.get('g')));H=F(d.get('hi',d.get('g')));G=(L+H)/2
 assert dot(y,target(G))==scale(d,G)>0
 A=[solve(c+[i],[0,0,0,0,1]) for i in p];B=[solve(c+[i],target(F(0))) for i in p]
 Q=(base/f'CorrelationGapBlockPrivateSimplex{k:02d}.lean').read_text()
 LA=getvec(Q,'a',n,20);LB=getvec(Q,'b',n,20)
 assert integer_def(Q,'pivot',r':=!\[([^\]]+)\]')==p,k
 assert finset(Q,'C')==set(c) and finset(Q,'S')==set(S)
 assert getvec(Q,'w',1,5)[0]==y and getvec(Q,'W',1,n)[0]==W
 source_checks['private_cells']+=1
 def law(j,g):return [x*g+y for x,y in zip(A[j],B[j])]
 for i in range(n):
  cnt['vertices']+=1
  if L!=H:
   assert A[i]==LA[i] and B[i]==LB[i],(k,i)
   cnt['affine_identity']+=40
  for g in set([L,G,H]):
   z=law(i,g)
   assert z==[x*g+y for x,y in zip(LA[i],LB[i])]
   assert min(z)>=0 and [dot(col,z) for col in zip(*phi)]==target(g)
   assert all(z[x]==0 for x in range(20) if x not in S)
   assert [z[x] for x in p]==[scale(d,g)/W[j] if j==i else F(0) for j in range(n)]
   # Each bit marginal and two types of distinct bit-pair agree exactly.
   assert dot([sum(t) for t in P],z)/9==F(1,3)
   assert dot([sum(ti*(ti-1) for ti in t) for t in P],z)/18==F(1,9)
   assert dot([t[0]*t[1]+t[1]*t[2]+t[0]*t[2] for t in P],z)/27==F(1,9)
   cnt['endpoint_moments']+=1
 if k not in D:
  assert n==1
  out.append(dict(cell=k,vertices=n,zero_dimensional=True));continue
 DD=D[k];K=F(DD['best']);Z=Y[k];fix=Z['fixed'];assert F(Z['K'])==K
 r=max(tv(law(i,G),law(j,G)) for i,j in itertools.product(range(n),repeat=2))/scale(d,G)
 E=set((i,j) for i,j in itertools.product(range(n),repeat=2) if tv(law(i,G),law(j,G))==r*scale(d,G))
 rec=(base/f'CorrelationGapBlockPrivateSimplexRectangle{k:02d}.lean').read_text()
 X,BX=[set(map(int,re.search(r'def '+name+r':Finset \(Fin \d+\):=\{([^}]+)\}',rec)[1].split(','))) for name in ('A','B')]
 assert E==set(itertools.product(X,BX))|set(itertools.product(BX,X))
 for i,j in itertools.product(range(n),repeat=2):
  for g in [L,H]:
   assert tv(law(i,g),law(j,g))<=r*scale(d,g)
   cnt['pairs']+=1
  assert [x*scale(d,H) for x in diff(law(i,L),law(j,L))]==[x*scale(d,L) for x in diff(law(i,H),law(j,H))]
  cnt['homothety']+=1
 for x in range(20):
  signs={diff(law(i,G),law(j,G))[x]>0 for i,j in itertools.product(X,BX) if diff(law(i,G),law(j,G))[x]!=0}
  assert len(signs)<=1
 wc={p[i]:W[i] for i in range(n)}
 tight=set()
 for row in Z['rows']:
  sig=row['sign'];dual=list(map(F,row['dual']));errs=[]
  for i in S:
   for s in ([sig[fix.index(i)]] if i in fix else [-1,1]):
    e=abs(s*wc.get(i,0)-dot(dual,phi[i]));assert e<=K, (k,i,s,e,K)
    errs.append((i,e));cnt['dual_checks']+=1
  assert max(e for i,e in errs)==F(row['max'])
  assert sorted({i for i,e in errs if e==K})==row['tight']
  tight.update(row['tight'])
 # All equality directions must be supported by this one-dimensional kernel.
 assert len(tight)-len(rref(mat(sorted(tight)))[1])==1
 support,z=DD['winners'][0];assert set(support)<=tight
 circ=[F(0)]*20
 for i,zz in zip(support,z):circ[i]=F(zz)
 assert [dot(col,circ) for col in zip(*phi)]==[0]*5
 assert sum(wc.get(i,0)*abs(circ[i]) for i in S)==K*sum(map(abs,circ))
 # Compare each certificate with the actual formal source, not only
 # the generating JSON. The two fixed knots reuse the matching open cell.
 mc={5:3,6:4}.get(k,k)
 Msrc=(base/f'CorrelationGapBlockMetricCell{mc:02d}.lean').read_text()
 assert finset(Msrc,'S')==set(S) and finset(Msrc,'U')==tight
 assert getvec(Msrc,'c',1,20)[0]==[wc.get(i,0) for i in range(20)]
 assert getvec(Msrc,'K',1,1)[0]==[K]
 assert getvec(Msrc,'circuit',1,20)[0]==circ
 yy=next(l for l in Msrc.splitlines() if l.startswith('def y(b:Bool)'))
 values=[F(x) for x in re.findall(r'\((-?\d+(?:/\d+)?):ℚ\)',yy)]
 assert values==list(map(F,Z['rows'][1]['dual']+Z['rows'][0]['dual']))
 q=re.search(r'twoSigns \((\d+):Fin 20\) (\d+) b x s',Msrc)
 assert list(map(int,q.groups()))==fix
 source_checks['metric_cells']+=1
 v=[wc[i]*circ[i] for i in p];M=sum(x for x in v if x>0)
 assert M==-sum(x for x in v if x<0)>0
 a=[max(0,x)/M for x in v];b=[max(0,-x)/M for x in v]
 Q=(base/f'CorrelationGapBlockPrivateSimplexMetric{k:02d}.lean').read_text()
 assert getvec(Q,'aQ',1,n)[0]==a and getvec(Q,'bQ',1,n)[0]==b
 assert sum(a)==sum(b)==1 and tv(a,b)==1
 for g in set([L,G,H]):
  z=[sum((a[i]-b[i])*law(i,g)[j] for i in range(n)) for j in range(20)]
  assert z==[scale(d,g)/M*x for x in circ]
  assert sum(map(abs,z))/2==scale(d,g)/K
  cnt['sharp_witnesses']+=1
 out.append(dict(cell=k,vertices=n,K=str(K),r=str(r),condition=str(K*r),rectangle=[[label(p[i]) for i in sorted(X)],[label(p[i]) for i in sorted(BX)]],lower_witness_norm=str(M),tight_types=[label(x) for x in sorted(tight)]))
 print(out[-1],flush=True)
# Independently re-derive the exact support restrictions from all 151
# signed profile duals for each relevant segment. No rigidity JSON used.
profile=json.load(open(root/'global-min-three-cert.json'))
masks=json.load(open(root/'three-pair-certs.json'))
roots=[(0,0,0),(0,1,1),(0,2,2),(0,3,3),(1,1,1)]
# Enumerate the vertices of the four-moment probability polytope directly.
# A vertex has linearly independent columns, hence at most four positive entries.
vtx=set()
for n in range(1,5):
 for ids in itertools.combinations(range(20),n):
  M=[[phi[i][j] for i in ids]+[target(F(0))[j]] for j in range(4)]
  R,piv=rref(M)
  if piv!=list(range(n)):continue
  zs=[R[i][-1] for i in range(n)]
  if any(w<=0 for w in zs):continue
  G=sum(phi[i][4]*z for i,z in zip(ids,zs))-F(1,3)
  vtx.add((frozenset(ids),G))
print('four-moment support/gap vertices',len(vtx))
support_audit=[]
for seg in sorted({d['segment'] for d in C}):
 rec=profile[seg];L,H,a,b=map(F,[rec['l'],rec['r'],rec['a'],rec['b']]);cells=[i for i,d in enumerate(C) if d['segment']==seg]
 S=set(C[cells[0]]['pivots']+C[cells[0]]['complement'])
 assert all(S==set(C[k]['pivots']+C[k]['complement']) for k in cells)
 active=[];tight=[];excluded=[]
 for j,(m,v) in enumerate(zip(masks,rec['dual'])):
  v=list(map(F,v));sig=list(map(F,m['mask']));W=F(m['W'])
  rew=[sig[roots.index(t)] if t in roots else F(1) for t in P]
  sl=[dot(v,f)-r for f,r in zip(phi,rew)]
  assert min(sl)>=0,(seg,j,sl)
  e=[2*(a*g+b)+W-dot(v,target(g)) for g in (L,H)]
  assert min(e)>=0,(seg,j,e)
  if e==[0,0]:
   zs={i for i,x in enumerate(sl) if x==0}
   active.append(j)
   if not zs<=S:
    gaps=[g for q,g in vtx if q<=zs]
    if gaps:
     gl,gh=min(gaps),max(gaps)
     assert gh<=L or H<=gl,(seg,j,gl,gh,L,H,zs,S)
     excluded.append((j,str(gl),str(gh)))
    else:excluded.append((j,'empty','empty'))
   if zs==S:tight.append(j)
 assert tight,(seg,S,active)
 support_audit.append(dict(segment=seg,cells=cells,active_masks=active,full_support_masks=tight,excluded_masks=excluded,pointwise_checks=151*20,endpoint_checks=302))
 print('support',support_audit[-1])
cnt['profile_pointwise']=sum(x['pointwise_checks'] for x in support_audit)
cnt['profile_endpoints']=sum(x['endpoint_checks'] for x in support_audit)
# Check the paper's printed values against the independent reconstruction.
paper=(root.parent/'Sharp_Distortion_Private_Moment_Simplexes.tex').read_text()
def latex_num(x):
 x=x.replace('$','').replace(' ','').replace(r'\,','')
 x=re.sub(r'\\frac\{(-?\d+)\}\{(\d+)\}',r'\1/\2',x)
 return F(x)
dist=paper.split(r'\label{tab:dist}')[0].split(r'\toprule Cell&Gap')[1]
for ln in dist.splitlines():
 if not re.match(r'^\d&',ln):continue
 k,interval,T,K,r,condition=ln.removesuffix(r'\\').split('&');k=int(k)
 data=out[k]
 assert [latex_num(x) for x in (K,r,condition)]==[F(data[x]) for x in ('K','r','condition')],k
 ll,hh=interval.replace('$','').strip('()').split(',')
 assert [latex_num(ll),latex_num(hh)]==[F(C[k]['lo']),F(C[k]['hi'])]
 T=T.replace('$','').replace(' ','')
 T=re.sub(r'\\frac\{(-?\d+)\}\{(\d+)\}',r'\1/\2',T)
 slope,intercept=T.split('G');assert F(slope)==F(C[k]['scale_slope']) and F(intercept)==F(C[k]['scale_intercept'])
 source_checks.setdefault('paper_metric_rows',0);source_checks['paper_metric_rows']+=1
dual=paper.split(r'\label{tab:duals}')[0].split(r'\toprule Cell&First anchor')[1]
for ln in dual.splitlines():
 if not re.match(r'^\d&',ln):continue
 k,a,b,sign,y=ln.removesuffix(r'\\').split('&');k=int(k)
 z=Y[k];assert [a,b]==[label(x) for x in z['fixed']]
 expect=z['rows'][int(sign=='+')]['dual']
 assert [latex_num(v) for v in y.replace('$','').strip('()').split(',')]==list(map(F,expect)),k
 source_checks.setdefault('paper_dual_rows',0);source_checks['paper_dual_rows']+=1
assert source_checks['paper_metric_rows']==5 and source_checks['paper_dual_rows']==10
# Normalizer, listed types and private weights, circuits, and rectangles.
types={label(i):i for i in range(20)}
norm=paper.split('The normalizers are')[1].split(r'\end{array}')[0]
for ln in norm.splitlines():
 if not re.match(r'^\d',ln):continue
 ks,*y=ln.removesuffix(r'\\').split('&')
 for k in map(int,ks.split(',')):
  assert list(map(F,y))==list(map(F,C[k]['normalizer']))
  source_checks.setdefault('paper_normalizers',0);source_checks['paper_normalizers']+=1
for k,complement,wp in re.findall(r'Cell (\d): complement ([0-9, ]+); private types and weights: ([^\n]+)',paper):
 k=int(k);assert [types[x.strip()] for x in complement.split(',')]==C[k]['complement']
 wdict={types[x]:F(y) for x,y in re.findall(r'(\d{3}):(\d+)',wp)}
 assert wdict==dict(zip(C[k]['pivots'],map(F,C[k]['private_coeffs'])))
 source_checks.setdefault('paper_weight_rows',0);source_checks['paper_weight_rows']+=1
rect=paper.split('The rectangles are')[1].split(r'\end{array}')[0]
for ln in rect.splitlines():
 if not re.match(r'^\d',ln):continue
 ks,a,b=ln.split('&');X=frozenset(re.findall(r'\d{3}',a));B=frozenset(re.findall(r'\d{3}',b))
 for k in map(int,ks.split(',')):
  assert {X,B}=={frozenset(x) for x in out[k]['rectangle']}
  source_checks.setdefault('paper_rectangles',0);source_checks['paper_rectangles']+=1
circ_text=paper.split('one of the following signed circuits')[1].split(r'\end{array}')[0]
for ln in circ_text.splitlines():
 if not re.match(r'^\d',ln):continue
 ks,flow=ln.split('&');z=dict((types[x],F(y)) for x,y in re.findall(r'(\d{3}):(-?\d+)',flow))
 for k in map(int,ks.split(',')):
  support,val=D[k]['winners'][0];assert z==dict(zip(support,map(F,val)))
  source_checks.setdefault('paper_circuits',0);source_checks['paper_circuits']+=1
single=paper.split('Singleton cells:')[1].split('They are determined')[0]
supports=re.findall(r'\\\{([0-9,]+)\\\}',single)
for k,st in zip([2,7,8],supports):
 assert {types[x] for x in st.split(',')}==set(C[k]['pivots']+C[k]['complement'])
assert len(supports)==3
assert [source_checks[x] for x in ('paper_normalizers','paper_weight_rows','paper_rectangles','paper_circuits')]==[7,5,7,5]
print(cnt)
(root/'w431-independent-simplex-audit.json').write_text(json.dumps(dict(cells=out,counts=cnt,source_checks=source_checks,support_audit=support_audit),indent=2))
