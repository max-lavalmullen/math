import MathProofs.ThreeWiseSharp.TV

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
open CorrelationGapAlmostIndependent
open CorrelationGapFinite (expect HasMarginals hit total Admissible empty)
noncomputable section

theorem nonneg_scale_admissible (k : ℝ) (hk : 0≤k) (f : Payoff)
    (h : Admissible f) : Admissible (fun S => k*f S) := by
  refine ⟨fun S => mul_nonneg hk (h.1 S),
    fun S T hST => mul_le_mul_of_nonneg_left (h.2.1 S T hST) hk, fun S T => ?_⟩
  simp only [←mul_add]
  exact mul_le_mul_of_nonneg_left (h.2.2 S T) hk

theorem eta_mono {u v : ℝ} (h : u≤v) (hs : v<separationNumerator) :
    u/(1-u/separationNumerator) ≤ v/(1-v/separationNumerator) := by
  have pos : 0<separationNumerator := by norm_num [separationNumerator]
  rw [div_le_div_iff₀ (sub_pos.mpr ((div_lt_one pos).mpr (h.trans_lt hs)))
    (sub_pos.mpr ((div_lt_one pos).mpr hs))]
  norm_num [separationNumerator] at *
  nlinarith only [h]

theorem arbitrary_payoff_total_variation (x : RV) (hx : ∀ i,0≤x i ∧ x i≤1)
    (d : ℝ) (hd : Best x d) (p : Unrestricted) (hp : HasMarginals p x)
    (f : Payoff) (hf : Admissible f) (hOne : expect p f=1)
    (D : ℝ) (hD : D=expect (shift x d) f-11/16) (hSmall : D<separationNumerator) :
    let η := D/(1-D/separationNumerator)
    lawDistance p uniformSingleton ≤ Real.sqrt (6*η)+((128/5:ℝ)+32/11)*η := by
  let a := f empty
  let m := 1-a
  have ha : 0≤a := hf.1 empty
  have hq := (best_is_independent hx hd).1
  have hb := normalized_best x hx d hd p hp _ (CorrelationGapFinite.normalized_admissible hf) (sub_self _)
  rw [CorrelationGapFinite.expect_shift _ _ hp,CorrelationGapFinite.expect_shift _ _ hq,hOne] at hb
  have hDa : (5/16:ℝ)*a≤D := by
    dsimp [a]
    linarith only [hD,hb]
  have hD5 : D<5/16 := hSmall.trans (by norm_num [separationNumerator])
  have hm : 0 < m := by
    dsimp [m]
    linarith only [hDa,hD5]
  let g : Payoff := fun S => m⁻¹*(f S-a)
  have hg : Admissible g := nonneg_scale_admissible _ (inv_nonneg.mpr hm.le) _
    (CorrelationGapFinite.normalized_admissible hf)
  have hg0 : g empty=0 := by simp [g,a]
  have hpG : expect p g=1 := by
    unfold g
    rw [expect_pay_scale,CorrelationGapFinite.expect_shift _ _ hp,hOne]
    exact inv_mul_cancel₀ hm.ne'
  let D' := (D-(5/16:ℝ)*a)/m
  have hD' : D'=expect (shift x d) g-11/16 := by
    unfold D' g
    rw [expect_pay_scale,CorrelationGapFinite.expect_shift _ _ hq]
    rw [inv_mul_eq_div]
    apply (div_eq_iff hm.ne').mpr
    have eq := div_mul_cancel₀ (expect (shift x d) f-a) hm.ne'
    change (D-(5/16:ℝ)*a) = ((expect (shift x d) f-a)/m-11/16)*m
    dsimp [m] at eq ⊢
    nlinarith only [eq,hD]
  have hDle : D'≤D := by
    apply (div_le_iff₀ hm).mpr
    dsimp [m]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hD5.le)]
  have H := normalized_payoff_total_variation x hx d hd p hp g hg hg0 hpG D' hD' (hDle.trans_lt hSmall)
  have ηle := eta_mono hDle hSmall
  have rs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ηle (by norm_num : (0:ℝ)≤6))
  dsimp only at H ⊢
  linarith only [H,rs,ηle]

#print axioms arbitrary_payoff_total_variation
end
end MathProofs.ConcaveCoverage.Box
