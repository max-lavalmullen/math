import MathProofs.OrderValueFourBernoulli.BernVertexRaw
import MathProofs.OrderValueFourBernoulli.BernVertexChecker
namespace FourBernoulliIntervals
open OrderValue
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

structure BernIBox where
 (lo hi : Fin 4→ℤ)
def bernIVertex (C : BernIBox) (b : Fin 4→Bool) : Fin 4→ℤ :=
 fun i=>if b i then C.hi i else C.lo i
def bernRawQBox (C : BernIBox) : BernQBox :=
 ⟨fun i=>bernQVal (C.lo i),fun i=>bernQVal (C.hi i)⟩
def bernRawVertexCheck (C : BernIBox) (m : Nat) : Bool :=
 decide (∀ b : Fin 4→Bool, bernRawMargin (bernIVertex C b) m=true)
theorem bernRawQVertex (C : BernIBox) (b : Fin 4→Bool) :
 bernQVertex (bernRawQBox C) b=(fun i=>(bernIVertex C b i:ℚ)/(bernScale:ℚ)) := by
 funext i
 cases h : b i <;> simp [bernQVertex,bernRawQBox,bernIVertex,bernQVal,bernScale,h]

theorem bernRawVertexCheck_implies (C : BernIBox) (m : Nat) (ok : bernRawVertexCheck C m=true) :
 bernVertexCheck (bernRawQBox C) m=true := by
 simp only [bernRawVertexCheck,decide_eq_true_eq] at ok
 simp only [bernVertexCheck,decide_eq_true_eq]
 intro b
 rw [bernRawQVertex]
 exact bernRawMargin_sound _ _ (ok b)

def eq4VtxIBox (C : Eq4FullBox) : BernIBox :=
 ⟨![C.e.lo,C.p.lo,C.q.lo,281474976710656],![C.e.hi,C.p.hi,C.q.hi,281474976710656]⟩
theorem eq4VtxIBox_eq (C : Eq4FullBox) : bernRawQBox (eq4VtxIBox C)=eq4VtxQBox C := by
 unfold bernRawQBox eq4VtxIBox eq4VtxQBox
 congr 1 <;> funext i <;> fin_cases i <;> norm_num [bernRawQBox,eq4VtxIBox,eq4VtxQBox,bernQVal]
theorem eq4Raw_cover {C : Eq4FullBox} {m : Nat}
 (e0 : 0≤C.e.lo) (e1 : C.e.hi≤281474976710656)
 (p0 : 0≤C.p.lo) (p1 : C.p.hi≤281474976710656)
 (q0 : 0≤C.q.lo) (q1 : C.q.hi≤281474976710656)
 (ok : bernRawVertexCheck (eq4VtxIBox C) m=true) : eq4FullCover C := by
 have K:=bernRawVertexCheck_implies _ _ ok
 rw [eq4VtxIBox_eq] at K
 exact eq4Vtx_cover e0 e1 p0 p1 q0 q1 K
#print axioms bernRawVertexCheck_implies
#print axioms eq4Raw_cover
end FourBernoulliIntervals
