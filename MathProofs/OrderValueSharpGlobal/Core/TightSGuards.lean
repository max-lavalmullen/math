import MathProofs.OrderValueSharpGlobal.Core.AnalyticCaps
import MathProofs.OrderValueSharpGlobal.Core.RCaps
namespace SharpIntervals
open OrderValue

def tightGuard (I : RInputs) (K : B) : Bool :=
  let e := sub (mul (mul K (sub uno I.s)) haf) I.s
  let eps := sub I.d2 (mul e I.t2)
  let den := add (sub uno I.A) (mul I.A haf)
  let A := div (sub I.A (mul (mul K (mul I.A haf)) haf)) den
  let twok := add (rat 2 1) K
  decide (0 < I.A.lo) && rGuards I &&
  decide (0 ≤ e.lo) && decide (0 ≤ eps.lo) &&
  decide (0 < den.lo) && decide (0 < twok.lo) && decide (0 ≤ A.lo) &&
  decide (A.hi ≤ twok.lo)

theorem tightGuard_sound {I : RInputs} {K : B}
    {a b x y z p k : ℝ}
    (ha : Inside I.A a) (hK : Inside K k)
    (hs : Inside I.s ((p-x)/(1-b))) (hcb : Inside I.cb (1-b)) (hba : Inside I.gap (b-a))
    (hd₂ : Inside I.d2 (z-p)) (hd₃ : Inside I.d3 (y-x))
    (ht₂ : Inside I.t2 (a-(p+z)/2)) (ht₃ : Inside I.t3 (a-(x+y)/2))
    (H : tightGuard I K = true) :
    let e := k*(1-(p-x)/(1-b))/2-(p-x)/(1-b)
    let t₂ := (a-p+(a-z))/2
    let t₃ := (a+(a-y)-x)/2
    let τ := 1-((a-k/2*(a/2))/(1-a+a/2))/(2+k)
    0 < a ∧ a < b ∧ b < 1 ∧
    p ≤ z ∧ x ≤ y ∧ 0 < t₂ ∧ 0 < t₃ ∧
    0 ≤ e ∧ e*t₂ ≤ a-p-(a-z) ∧ 0 ≤ τ ∧ τ ≤ 1 := by
  simp only [tightGuard,rGuards,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at H
  rcases H with ⟨A0,Ba,Cb,_,D2,D3,T2,T3,_,E0,Ep,Eu,Et,Da,Db⟩
  have d2 := hd₂
  have d3 := hd₃
  have t2 := ht₂
  have t3 := ht₃
  have e := sub_sound (mul_sound (mul_sound hK (sub_sound inside_uno hs)) inside_haf) hs
  have eps := sub_sound d2 (mul_sound e t2)
  have den := add_sound (sub_sound inside_uno ha) (mul_sound ha inside_haf)
  have ee := div_sound (sub_sound ha (mul_sound (mul_sound hK (mul_sound ha inside_haf)) inside_haf)) den Eu
  have two : Inside (rat 2 1) 2 := by simpa using contains_rat 2 1 (by decide)
  have tt := add_sound two hK
  have T0 := inside_positive tt Et
  have Epos := inside_nonneg ee Da
  have Eub := ee.2.trans ((val_mon Db).trans tt.1)
  have W0 := sub_nonneg.mpr ((div_le_one T0).2 Eub)
  have W1 := sub_le_self 1 (div_nonneg Epos T0.le)
  have a0 := inside_positive ha A0
  have ab := sub_pos.mp (inside_positive hba Ba)
  have b1 := sub_pos.mp (inside_positive hcb Cb)
  have d2p := sub_nonneg.mp (inside_nonneg d2 D2)
  have d3p := sub_nonneg.mp (inside_nonneg d3 D3)
  have t2p := inside_positive t2 T2
  have t3p := inside_positive t3 T3
  have e0 := inside_nonneg e E0
  have eb := sub_nonneg.mp (inside_nonneg eps Ep)
  dsimp only
  refine ⟨a0,ab,b1,d2p,d3p,?_,?_,?_,?_,?_,?_⟩
  · convert t2p using 1 <;> ring
  · convert t3p using 1 <;> ring
  · convert e0 using 1 <;> ring
  · convert eb using 1 <;> ring
  · convert W0 using 1 <;> ring
  · convert W1 using 1 <;> ring

#print axioms tightGuard_sound
end SharpIntervals
