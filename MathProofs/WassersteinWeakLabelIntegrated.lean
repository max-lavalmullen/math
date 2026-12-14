import MathProofs.WassersteinWeakDerivativeFubini

/-! The label-square source derivative can be integrated in the full
target, using only boundedness of the true label ratio and joint L¹
of the two densities and their source derivatives. -/
open MeasureTheory Set Filter
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem weakDirectionalDerivative_label_integrated {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : Measure E} {ν : Measure Z} [SigmaFinite μ] [SigmaFinite ν] {U : Set E} (e : E)
    (p r pd rd : E → Z → ℝ)
    (mp : Measurable (Function.uncurry p)) (mr : Measurable (Function.uncurry r))
    (ip : Integrable (Function.uncurry p) (μ.prod ν))
    (ipd : Integrable (Function.uncurry pd) (μ.prod ν))
    (ird : Integrable (Function.uncurry rd) (μ.prod ν))
    (h : ∀ᵐ y ∂μ.prod ν, 0 ≤ p y.1 y.2 ∧ p y.1 y.2 ≤ r y.1 y.2)
    (weak : ∀ᵐ z ∂ν, weakDirectionalDerivative μ U e (fun x ↦ (p x z)^2/r x z)
      (fun x ↦ 2*(p x z/r x z)*pd x z-(p x z/r x z)^2*rd x z)) :
    weakDirectionalDerivative μ U e (fun x ↦ ∫ z,(p x z)^2/r x z ∂ν)
      (fun x ↦ ∫ z,2*(p x z/r x z)*pd x z-(p x z/r x z)^2*rd x z ∂ν) := by
  let Q (y : E × Z) := p y.1 y.2 / r y.1 y.2
  have mQ : Measurable Q := mp.div mr
  have bQ : ∀ᵐ y ∂μ.prod ν, Q y ∈ Icc (0:ℝ) 1 := h.mono fun y hy ↦ by
    by_cases H : 0 < r y.1 y.2
    · exact ⟨div_nonneg hy.1 H.le,(div_le_one H).mpr hy.2⟩
    · have r0 : r y.1 y.2 = 0 := le_antisymm (le_of_not_gt H) (hy.1.trans hy.2)
      simp [Q,r0]
  have helper {f : E × Z → ℝ} (iF : Integrable f (μ.prod ν)) :
      Integrable (fun y ↦ Q y*f y) (μ.prod ν) := by
    apply iF.norm.mono' (mQ.aestronglyMeasurable.mul iF.aestronglyMeasurable)
    filter_upwards [bQ] with y hy
    change ‖Q y*f y‖ ≤ ‖f y‖
    rw [norm_mul,Real.norm_eq_abs (Q y),abs_of_nonneg hy.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hy.2
  have L : Integrable (Function.uncurry (fun x z ↦ (p x z)^2/r x z)) (μ.prod ν) := by
    apply (helper ip).congr
    exact Eventually.of_forall fun y ↦ by
      change Q y*p y.1 y.2 = (p y.1 y.2)^2/r y.1 y.2
      dsimp [Q]
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
  have A : Integrable (fun y ↦ 2*(Q y*pd y.1 y.2)) (μ.prod ν) := (helper ipd).const_mul 2
  have B := helper (helper ird)
  have M : Integrable (Function.uncurry (fun x z ↦ 2*(p x z/r x z)*pd x z-
      (p x z/r x z)^2*rd x z)) (μ.prod ν) := by
    apply (A.sub B).congr
    exact Eventually.of_forall fun y ↦ by
      change 2*(Q y*pd y.1 y.2)-Q y*(Q y*rd y.1 y.2) =
        2*Q y*pd y.1 y.2-(Q y)^2*rd y.1 y.2
      ring
  exact weakDirectionalDerivative_integrate_joint_L1 e _ _ weak L M

#print axioms weakDirectionalDerivative_label_integrated
end
end WassersteinHarmonicMapUniqueness
