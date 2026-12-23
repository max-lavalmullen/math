import MathProofs.WassersteinGaussianTargetJetTail

/-! The two actual entropy multipliers have uniform polynomial growth
on each Gaussian observation fiber, without a uniform positive
lower bound across the entire target. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussianEntropyMultiplier_tail {q : ℕ} {s : ℝ≥0} (hs : s ≠ 0)
    (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ] {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (z : HeatCoord q) (j : Fin q),
      |1+Real.log (observationDensity (gaussianHeatObservation s hs) μ z)| ≤ K*(1+heatNormSq z) ∧
      |gaussianObservedScore hs μ j z| ≤ K*(1+heatNormSq z) := by
  let t : ℝ := s
  have ht : 0 < t := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let N := Real.log (heatNormalizingConstant q t)
  let K₁ := 1+|N|+R/(2*t)+R/(4*t)+1/(2*t)
  let K₂ := (1+Real.sqrt R)/(2*t)
  have hk₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hk₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨K₁+K₂,by positivity,?_⟩
  intro z j
  let S := heatNormSq z
  let ρ := observationDensity (gaussianHeatObservation s hs) μ z
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hp : 0 ≤ 1+S := by positivity
  obtain ⟨hρ,lo,hi⟩ := gaussian_heat_uniform_log_bounds (s:=s) ht le_rfl le_rfl μ hu z
  change N-(2*(S+R))/(4*t) ≤ Real.log ρ at lo
  change Real.log ρ ≤ N-(S/2-R)/(4*t) at hi
  have el : (2*(S+R))/(4*t) = S/(2*t)+R/(2*t) := by ring
  have eh : (S/2-R)/(4*t) = S/(8*t)-R/(4*t) := by ring
  rw [el] at lo
  rw [eh] at hi
  have lB : |1+Real.log ρ| ≤ K₁*(1+S) := by
    have pS : 0 ≤ S/(8*t) := by positivity
    have pR : 0 ≤ R/(2*t) := by positivity
    have pR' : 0 ≤ R/(4*t) := by positivity
    have pa : 0 ≤ 1/(2*t) := by positivity
    have aL : 1/(2*t) ≤ K₁ := by dsimp [K₁]; linarith [abs_nonneg N]
    have mS : S/(2*t) ≤ K₁*S := by
      rw [div_eq_mul_inv]
      simpa only [one_div,mul_comm] using mul_le_mul_of_nonneg_right aL hS
    have AL : -K₁ ≤ 1+N-R/(2*t) := by dsimp [K₁]; linarith [neg_abs_le N]
    have AH : 1+N+R/(4*t) ≤ K₁ := by dsimp [K₁]; linarith [le_abs_self N]
    apply abs_le.mpr
    rw [mul_add,mul_one]
    constructor <;> linarith [mul_nonneg hk₁ hS]
  have vj : (z j)^2 ≤ S :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k)) (Finset.mem_univ j)
  have av : |z j| ≤ 1+S := by
    apply abs_le.mpr
    exact ⟨by nlinarith [sq_nonneg (z j+1)],by nlinarith [sq_nonneg (z j-1)]⟩
  have qv : |z j| + Real.sqrt R ≤ (1+Real.sqrt R)*(1+S) := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg R) hS]
  refine ⟨lB.trans (mul_le_mul_of_nonneg_right (by linarith) hp),?_⟩
  exact (gaussian_score_linear_bound hs ht le_rfl μ hu j z).trans
    ((div_le_div_of_nonneg_right qv (by positivity)).trans (by
      have e : (1+Real.sqrt R)*(1+S)/(2*t) = K₂*(1+S) := by dsimp [K₂]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hp))

#print axioms gaussianEntropyMultiplier_tail
end
end WassersteinHarmonicMapUniqueness
