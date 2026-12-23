import MathProofs.WassersteinWeakBoundedProduct
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The weak chain identity for (p^2/r) on compact positive density
slices. The numerator needs only a bounded weak directional derivative
model, not any source differentiability. -/
open ContinuousLinearMap Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem exists_smooth_reciprocal_extension {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
      ∀ t ∈ Icc a b, F t = t⁻¹ ∧ deriv F t = -(t^2)⁻¹ := by
  let c := (a+b)/2
  let r := (b-a)/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  let p : ContDiffBump c := ⟨r+a/3,r+2*a/3,by linarith,by linarith⟩
  let F (t : ℝ) := p t * t⁻¹
  have hp0 : (0:ℝ) ∉ tsupport (p : ℝ → ℝ) := by
    rw [p.tsupport_eq]
    intro j
    rw [Metric.mem_closedBall,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hc] at j
    change c ≤ r+2*a/3 at j
    dsimp [c,r] at j
    linarith
  have hzero : ∀ᶠ t in 𝓝 (0:ℝ), F t = 0 := by
    filter_upwards [(isClosed_tsupport (p:ℝ→ℝ)).isOpen_compl.mem_nhds hp0] with t ht
    change t ∉ tsupport (p : ℝ → ℝ) at ht
    simp [F,image_eq_zero_of_notMem_tsupport ht]
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro t
    by_cases h : t = 0
    · subst t
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq hzero
    · exact p.contDiff.contDiffAt.mul (contDiffAt_inv ℝ h)
  intro t ht
  have tp : 0 < t := ha.trans_le ht.1
  have ht' : t ∈ ball c p.rIn := by
    rw [Metric.mem_ball,Real.dist_eq]
    change |t-c| < r+a/3
    rw [abs_lt]
    dsimp [c,r]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have P : ∀ᶠ y in 𝓝 t, p y = 1 := p.eventuallyEq_one_of_mem_ball ht'
  have EF : F =ᶠ[𝓝 t] (fun y ↦ y⁻¹) :=
    P.mono fun y hy ↦ by simp [F,hy]
  exact ⟨EF.eq_of_nhds,((hasDerivAt_inv tp.ne').congr_of_eventuallyEq EF).deriv⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem weakDirectionalDerivative_quadratic_quotient {U : Set E} (hU : IsOpen U) (e : E)
    {p r p' r' : E → ℝ}
    (ip : LocallyIntegrable p μ) (ir : LocallyIntegrable r μ)
    (ip' : Integrable p' μ) (ir' : Integrable r' μ)
    (wp : weakDirectionalDerivative μ U e p p') (wr : weakDirectionalDerivative μ U e r r')
    {P a b : ℝ} (P0 : 0 ≤ P) (ha : 0 < a) (hab : a ≤ b)
    (hp : ∀ᵐ x ∂μ, |p x| ≤ P) (hr : ∀ᵐ x ∂μ, r x ∈ Icc a b) :
    weakDirectionalDerivative μ U e (fun x ↦ (p x)^2/r x)
      (fun x ↦ 2*(p x/r x)*p' x-(p x/r x)^2*r' x) := by
  have mP := ip.aestronglyMeasurable
  have mR := ir.aestronglyMeasurable
  have ps0 : LocallyIntegrable (fun x ↦ p x*p x) μ := by
    apply (locallyIntegrable_const (μ:=μ) (P*P)).mono (mP.mul mP)
    filter_upwards [hp] with x hx
    change ‖p x*p x‖ ≤ ‖P*P‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs (p x),Real.norm_eq_abs P,abs_of_nonneg P0]
    exact mul_le_mul hx hx (abs_nonneg _) P0
  have ps1 : Integrable (fun x ↦ p' x*p x+p' x*p x) μ := by
    have H : Integrable (fun x ↦ p' x*p x) μ := by
      apply (ip'.norm.const_mul P).mono' (ip'.aestronglyMeasurable.mul mP)
      filter_upwards [hp] with x hx
      change ‖p' x*p x‖ ≤ P*‖p' x‖
      rw [norm_mul,mul_comm P,Real.norm_eq_abs (p x)]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    exact H.add H
  have invb : ∀ᵐ x ∂μ, |(r x)⁻¹| ≤ a⁻¹ := hr.mono fun x hx ↦ by
    have r0 := ha.trans_le hx.1
    rw [abs_of_pos (inv_pos.mpr r0)]
    exact inv_anti₀ ha hx.1
  have ri0 : LocallyIntegrable (fun x ↦ (r x)⁻¹) μ := by
    apply (locallyIntegrable_const (μ:=μ) a⁻¹).mono mR.aemeasurable.inv.aestronglyMeasurable
    simpa only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)] using invb
  have ri1 : Integrable (fun x ↦ -(r x^2)⁻¹*r' x) μ := by
    apply (ir'.norm.const_mul ((a⁻¹)^2)).mono' (((mR.aemeasurable.pow_const 2).inv.neg).aestronglyMeasurable.mul ir'.aestronglyMeasurable)
    filter_upwards [invb] with x hx
    change ‖-(r x^2)⁻¹*r' x‖ ≤ (a⁻¹)^2 * ‖r' x‖
    rw [norm_mul,norm_neg,← inv_pow,Real.norm_eq_abs,abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (norm_nonneg _)
  obtain ⟨F,hF,HF⟩ := exists_smooth_reciprocal_extension ha hab
  have chain := weakDirectionalDerivative_chain_Icc hU e ir ir' wr hr (hF.of_le (by simp))
  have wi : weakDirectionalDerivative μ U e (fun x ↦ (r x)⁻¹) (fun x ↦ -(r x^2)⁻¹*r' x) := by
    intro ψ hψ hψC hψS
    rw [← integral_congr_ae (hr.mono fun x hx ↦ congrArg (fun z ↦ z * fderiv ℝ ψ x e) (HF _ hx).1),
      ← integral_congr_ae (hr.mono fun x hx ↦ congrArg (fun z ↦ (z*r' x)*ψ x) (HF _ hx).2)]
    exact chain ψ hψ hψC hψS
  have W := weakDirectionalDerivative_bounded_product hU e ps0 ri0 ps1 ri1
    (weakDirectionalDerivative_bounded_product hU e ip ip ip' ip' wp wp P0 P0 hp hp)
    wi (mul_nonneg P0 P0) (inv_nonneg.mpr ha.le)
    (hp.mono fun x hx ↦ by rw [abs_mul]; exact mul_le_mul hx hx (abs_nonneg _) P0) invb
  intro ψ hψ hψC hψS
  have W' := W ψ hψ hψC hψS
  rw [← integral_congr_ae (Eventually.of_forall fun x ↦ show (p x*p x)*(r x)⁻¹ * fderiv ℝ ψ x e =
      ((p x)^2/r x)*fderiv ℝ ψ x e by rw [pow_two,div_eq_mul_inv])]
  rw [← integral_congr_ae (Eventually.of_forall fun x ↦ show
      ((p' x*p x+p' x*p x)*(r x)⁻¹+(-(r x^2)⁻¹*r' x)*(p x*p x))*ψ x =
      (2*(p x/r x)*p' x-(p x/r x)^2*r' x)*ψ x by rw [← inv_pow,div_eq_mul_inv]; ring)]
  exact W'

#print axioms weakDirectionalDerivative_quadratic_quotient
end
end WassersteinHarmonicMapUniqueness
