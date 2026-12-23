import MathProofs.OrderValueFourBernoulli.BernVertexAllCover
import MathProofs.OrderValueFourBernoulli.BernVertexRawBox
namespace FourBernoulliIntervals
open OrderValue
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def eq4AllVtxIBox (C : Eq4AllBox) : BernIBox :=
 ⟨![C.e.lo,C.p.lo,C.q.lo,281474976710656-C.z.hi],
 ![C.e.hi,C.p.hi,C.q.hi,281474976710656-C.z.lo]⟩
theorem eq4AllVtxIBox_eq (C : Eq4AllBox) : bernRawQBox (eq4AllVtxIBox C)=eq4AllVtxQBox C := by
 unfold bernRawQBox eq4AllVtxIBox eq4AllVtxQBox
 congr 1 <;> funext i <;> fin_cases i <;>
 simp [bernRawQBox,eq4AllVtxIBox,eq4AllVtxQBox,bernQVal] <;> ring
theorem eq4AllRaw_cover {C : Eq4AllBox} {m : Nat}
 (e0 : 0≤C.e.lo) (e1 : C.e.hi≤281474976710656)
 (p0 : 0≤C.p.lo) (p1 : C.p.hi≤281474976710656)
 (q0 : 0≤C.q.lo) (q1 : C.q.hi≤281474976710656)
 (z0 : 0≤C.z.lo) (z1 : C.z.hi≤281474976710656)
 (ok : bernRawVertexCheck (eq4AllVtxIBox C) m=true) : eq4AllCover C := by
 have K:=bernRawVertexCheck_implies _ _ ok
 rw [eq4AllVtxIBox_eq] at K
 exact eq4AllVtx_cover e0 e1 p0 p1 q0 q1 z0 z1 K
#print axioms eq4AllRaw_cover
end FourBernoulliIntervals
