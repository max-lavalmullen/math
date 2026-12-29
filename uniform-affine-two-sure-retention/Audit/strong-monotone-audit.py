"""Independent, standard-library audit; uses direct branch enumeration,
barycentric integral, tree coverage and coordinatewise box dominance. Does not
call the generator or construct any hull."""
from fractions import Fraction as F
import json
from pathlib import Path
C=json.loads((Path(__file__).parent/'strong-monotone-envelope.json').read_text())
alpha=F(C['alpha']);assert alpha==F(173,1000)
seen=set();count=0
def actual(r,a,d,v):
    # independently evaluate the two branches
    arm=(v+d-F(3,2)*r) if r<=2*d else (v-r)
    vals=[d,r-a,2*v-2*r,arm]
    return F(0) if min(vals)<0 else min(vals)
def branch_points(a,d,v):
    # Explicit splits into r<=2d and r>=2d; in each range take
    # crossings of the five affine functions forming max/min.
    result={F(0),F(1)}
    for lo,hi,arm in [(F(0),min(F(1),2*d),(v+d,F(-3,2))),
                      (max(F(0),2*d),F(1),(v,F(-1)))]:
        if lo>hi:continue
        result.update([lo,hi])
        forms=[(F(0),F(0)),(d,F(0)),(-a,F(1)),(2*v,F(-2)),arm]
        for j,(b,a) in enumerate(forms):
            for e,c in forms[:j]:
                if a!=c:
                    x=(e-b)/(a-c)
                    if lo<=x<=hi:result.add(x)
    return result
def verify(node,box):
    global count
    a,b,c,d=box
    if node[0]=='d':
        x=(a+b)/2;verify(node[1],(a,x,c,d));verify(node[2],(x,b,c,d));return
    if node[0]=='v':
        y=(c+d)/2;verify(node[1],(a,b,c,y));verify(node[2],(a,b,y,d));return
    assert node[0]=='leaf';i=node[1];assert i not in seen;seen.add(i)
    l=C['leaves'][i];assert tuple(map(F,l['box']))==box
    x=b;y=d
    pts=[tuple(map(F,p)) for p in l['hull']]
    assert pts[0][0]==0 and pts[-1][0]==1
    slopes=[];area=F(0)
    B=branch_points(a,x,y)|{r for r,z in pts}
    for (r,z),(s,t) in zip(pts,pts[1:]):
        assert r<s
        slopes.append((t-z)/(s-r))
        area+=(s-r)*((2*r+s)*z+(r+2*s)*t)/3
        for p in B:
            if r<=p<=s:
                assert actual(p,a,x,y)*(s-r)<=(s-p)*z+(p-r)*t
                count+=1
    assert all(a>=b for a,b in zip(slopes,slopes[1:]))
    assert area==F(l['area'])
    e=F(0);assert e==F(l['error'])
    slack=alpha*(F(1,2)+c)-area-e
    assert slack==F(l['slack']) and slack>0
verify(C['tree'],(F(0),F(1),F(0),F(3,2)))
assert seen==set(range(len(C['leaves'])))
# outside d>1 the gap is zero, v>=3/2 uses g<=r/2.
assert F(1,3)<alpha*2
# Sharp 3-offer constant (267+4 sqrt(102))/321 lies below 4000/4173:
# isolate the positive radical, square it exactly.
a=F(4000,4173)*321-267
assert a>0 and a*a>16*102
print(len(seen),'cells;',count,'exact segment-majorization checks;',str(F(4)/(4+alpha)),'strictly above sharp three-offer constant')
