import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalBase
namespace OrderValue

/-- The upper envelope needs no sign assumption on the deficit penalty. -/
theorem two_line_penalty_general {B E t q d J e : ℝ}
    (_hB : 0 ≤ B) (hE0 : 0 ≤ E) (hE1 : E ≤ B)
    (ht : 0 < t) (hq : 0 < q)
    (ha : J ≤ d*((B-E)/q)) (hb : J ≤ d*(E/t)) :
    let x := B*t/(q+t)
    let v := d*B/(q+t)
    J-e*E ≤ max 0 (max (-(e*B)) (v-e*x)) := by
  dsimp only
  let x := B*t/(q+t)
  let v := d*B/(q+t)
  have hqt : 0 < q+t := add_pos hq ht
  have hx₁ : x/t=B/(q+t) := by
    dsimp [x]
    field_simp [ht.ne',hqt.ne']
    ring
  have hx₂ : (B-x)/q=B/(q+t) := by
    dsimp [x]
    field_simp [hq.ne',hqt.ne']
    ring
  have e₁ : (d/t-e)*x=v-e*x := by
    calc
      _ = d*(x/t)-e*x := by ring
      _ = _ := by rw [hx₁,← mul_div_assoc]
  have e₂ : d/q*(B-x)-e*x=v-e*x := by
    calc
      _ = d*((B-x)/q)-e*x := by ring
      _ = _ := by rw [hx₂,← mul_div_assoc]
  change J-e*E ≤ max 0 (max (-(e*B)) (v-e*x))
  by_cases h : E ≤ x
  · have H : J-e*E ≤ (d/t-e)*E := by
      calc
        _ ≤ d*(E/t)-e*E := sub_le_sub_right hb _
        _ = _ := by ring
    apply H.trans
    by_cases hsign : 0 ≤ d/t-e
    · exact ((mul_le_mul_of_nonneg_left h hsign).trans_eq e₁).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) hE0).trans (le_max_left _ _)
  · have h' := (lt_of_not_ge h).le
    have H : J-e*E ≤ d/q*B-(d/q+e)*E := by
      calc
        _ ≤ d*((B-E)/q)-e*E := sub_le_sub_right ha _
        _ = _ := by ring
    apply H.trans
    by_cases hsign : 0 ≤ d/q+e
    · calc
        _ ≤ d/q*B-(d/q+e)*x := sub_le_sub_left (mul_le_mul_of_nonneg_left h' hsign) _
        _ = d/q*(B-x)-e*x := by ring
        _ = v-e*x := e₂
        _ ≤ _ := (le_max_right _ _).trans (le_max_right _ _)
    · calc
        _ ≤ d/q*B-(d/q+e)*B :=
          sub_le_sub_left (mul_le_mul_of_nonpos_left hE1 (le_of_not_ge hsign)) _
        _ = -(e*B) := by ring
        _ ≤ _ := (le_max_left _ _).trans (le_max_right _ _)

/-- A pair of extremal affine branches removes the absolute-value penalty. -/
theorem first_two_general {E V B t q d J s α : ℝ}
    (hs : 0 ≤ s) (hB : 0 ≤ B) (hE0 : 0 ≤ E) (hE1 : E ≤ B)
    (ht : 0 < t) (hq : 0 < q)
    (ha : J ≤ d*((B-E)/q)) (hb : J ≤ d*(E/t)) :
    let opt := fun e : ℝ =>
      max 0 (max (-(e*B)) (d*B/(q+t)-e*(B*t/(q+t))))
    J+s*|E-V|-α*(E+V) ≤
      max (opt (α-s)-(α+s)*V) (opt (α+s)-(α-s)*V) := by
  let opt := fun e : ℝ => max 0 (max (-(e*B)) (d*B/(q+t)-e*(B*t/(q+t))))
  change _ ≤ max (opt (α-s)-(α+s)*V) (opt (α+s)-(α-s)*V)
  rcases le_total V E with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have H := two_line_penalty_general (e:=α-s) hB hE0 hE1 ht hq ha hb
    change J-(α-s)*E ≤ opt (α-s) at H
    apply le_trans _ (le_max_left _ _)
    linarith only [H]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have H := two_line_penalty_general (e:=α+s) hB hE0 hE1 ht hq ha hb
    change J-(α+s)*E ≤ opt (α+s) at H
    apply le_trans _ (le_max_right _ _)
    linarith only [H]

#print axioms two_line_penalty_general
#print axioms first_two_general
end OrderValue
