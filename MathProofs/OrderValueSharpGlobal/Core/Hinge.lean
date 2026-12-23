import MathProofs.OrderValueSharpGlobal.Core.TwoLineGeneral
namespace OrderValue

/-- The lower bound on continuation value changes branch at exactly the same
deficit as the upper bound on the extra information gain. -/
theorem joint_hinge_penalty {B E t q d J e k : ℝ}
    (hE0 : 0 ≤ E) (hE1 : E ≤ B)
    (ht : 0 < t) (hq : 0 < q) (hk : 0 ≤ k)
    (ha : J ≤ d*((B-E)/q)) (hb : J ≤ d*(E/t)) :
    J-e*E-k*max 0 (E-(B-E)/q*t) ≤
      max 0 (max (-((e+k)*B)) ((d-e*t)*B/(q+t))) := by
  let x := B*t/(q+t)
  let v := (d-e*t)*B/(q+t)
  let L := max 0 (max (-((e+k)*B)) v)
  have hqt : 0 < q+t := add_pos hq ht
  have hx₁ : x/t=B/(q+t) := by
    dsimp [x]
    field_simp [ht.ne',hqt.ne']
    ring
  have hx₂ : (B-x)/q=B/(q+t) := by
    dsimp [x]
    field_simp [hq.ne',hqt.ne']
    ring
  have hx₃ : (B-x)/q*t=x := by rw [hx₂]; dsimp [x]; ring
  have e₁ : (d/t-e)*x=v := by
    calc
      _ = d*(x/t)-e*x := by ring
      _ = _ := by
        rw [hx₁]
        dsimp [v,x]
        ring
  let f := fun y : ℝ => d*((B-y)/q)-e*y-k*(y-(B-y)/q*t)
  have fx : f x = v := by
    dsimp only [f]
    rw [hx₃,hx₂]
    calc
      _ = (d/t-e)*x := by rw [←hx₁]; ring
      _ = _ := e₁
  have fB : f B = -((e+k)*B) := by simp [f]; ring
  have fsub (y : ℝ) : f y = f 0-(d/q+e+k*(1+t/q))*y := by
    dsimp [f]
    ring
  by_cases h : E ≤ x
  · have hh : J-e*E-k*max 0 (E-(B-E)/q*t) ≤ (d/t-e)*E := by
      have K := mul_nonneg hk (le_max_left 0 (E-(B-E)/q*t))
      linarith only [K,hb,show d*(E/t)-e*E=(d/t-e)*E by ring]
    apply hh.trans
    by_cases hsig : 0 ≤ d/t-e
    · exact ((mul_le_mul_of_nonneg_left h hsig).trans_eq e₁).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsig) hE0).trans (le_max_left _ _)
  · have F : J-e*E-k*max 0 (E-(B-E)/q*t) ≤ f E := by
      have K := mul_le_mul_of_nonneg_left (le_max_right 0 (E-(B-E)/q*t)) hk
      dsimp [f]
      linarith only [K,ha]
    apply F.trans
    by_cases hsig : 0 ≤ d/q+e+k*(1+t/q)
    · calc
        f E ≤ f x := by
          rw [fsub E,fsub x]
          exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_of_not_ge h) hsig) _
        _ = v := fx
        _ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    · calc
        f E ≤ f B := by
          rw [fsub E,fsub B]
          exact sub_le_sub_left (mul_le_mul_of_nonpos_left hE1 (le_of_not_ge hsig)) _
        _ = -((e+k)*B) := fB
        _ ≤ L := (le_max_left _ _).trans (le_max_right _ _)

#print axioms joint_hinge_penalty
end OrderValue
