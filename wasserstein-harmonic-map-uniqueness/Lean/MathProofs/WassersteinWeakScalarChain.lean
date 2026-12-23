import MathProofs.WassersteinWeakDerivativeMollification
import MathProofs.WassersteinWeakProductLimit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Scalar chain rule for an actual local weak directional derivative.
Proved by compact mollification, strong L¹ approximation and genuine
pointwise integration by parts. -/
open ContinuousLinearMap Set Filter MeasureTheory Metric
open scoped Convolution ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem mollReal_mem_Icc (p : ContDiffBump (0:E)) {g : E → ℝ}
    (ig : LocallyIntegrable g μ) {a b : ℝ} (hb : ∀ᵐ x ∂μ, g x ∈ Icc a b)
    (x : E) : mollReal μ p g x ∈ Icc a b := by
  let m := p.normed μ
  have iM : Integrable m μ := p.continuous_normed.integrable_of_hasCompactSupport p.hasCompactSupport_normed
  have iF : Integrable (fun y ↦ m y*g (x-y)) μ :=
    p.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) p.continuous_normed ig x
  have B := (quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hb
  constructor
  · have H := integral_mono_ae (iM.mul_const a) iF (B.mono fun y hy ↦
      mul_le_mul_of_nonneg_left hy.1 (p.nonneg_normed y))
    rw [integral_mul_const,p.integral_normed,one_mul] at H
    exact H
  · have H := integral_mono_ae iF (iM.mul_const b) (B.mono fun y hy ↦
      mul_le_mul_of_nonneg_left hy.2 (p.nonneg_normed y))
    rw [integral_mul_const,p.integral_normed,one_mul] at H
    exact H

def sourceChainBump (δ : ℝ) (hδ : 0 < δ) (n : ℕ) : ContDiffBump (0:E) :=
  let r := δ / ((n:ℝ)+1)
  have hr : 0 < r := div_pos hδ (by positivity)
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

theorem weakDirectionalDerivative_chain_Icc {U : Set E} (hU : IsOpen U) (e : E)
    {g g' : E → ℝ} (ig : LocallyIntegrable g μ) (ig' : Integrable g' μ)
    (wg : weakDirectionalDerivative μ U e g g') {a b : ℝ}
    (hb : ∀ᵐ x ∂μ, g x ∈ Icc a b)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    weakDirectionalDerivative μ U e (fun x ↦ F (g x)) (fun x ↦ deriv F (g x)*g' x) := by
  intro ψ hψ hψC hψS
  obtain ⟨δ,hδ,hδU⟩ := hψC.isCompact.exists_cthickening_subset_open hU hψS
  let φ (n : ℕ) : ContDiffBump (0:E) := sourceChainBump (δ/2) (half_pos hδ) n
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (δ/2)/((n:ℝ)+1)) atTop (𝓝 0)
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    exact (tendsto_const_nhds (x := δ/2)).div_atTop H
  have hφ' : ∀ᶠ n in atTop, (φ n).rOut ≤ (2:ℝ)*(φ n).rIn :=
    Eventually.of_forall (fun n ↦ by dsimp [φ,sourceChainBump]; linarith)
  have hφδ (n : ℕ) : (φ n).rOut < δ := by
    change (δ/2)/((n:ℝ)+1) < δ
    have L : 1 ≤ (n:ℝ)+1 := by linarith [show 0 ≤ (n:ℝ) by positivity]
    exact (div_le_self (by positivity) L).trans_lt (half_lt_self hδ)
  let v (n : ℕ) := mollReal μ (φ n) g
  let w (n : ℕ) := mollReal μ (φ n) g'
  have vC (n : ℕ) : ContDiff ℝ ∞ (v n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (φ n).contDiff_normed ig
  have ww (n : ℕ) : Integrable (w n) μ := mollReal_integrable (φ n) ig'
  have vb (n : ℕ) (x : E) : v n x ∈ Icc a b := mollReal_mem_Icc (φ n) ig hb x
  have vae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ v n x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hφ' ig
  have wL : Tendsto (fun n ↦ ∫ x, |w n x-g' x| ∂μ) atTop (𝓝 0) :=
    mollReal_L1 hφ ⟨2,hφ'⟩ ig'
  have vD (n : ℕ) {x : E} (hx : x ∈ tsupport ψ) : fderiv ℝ (v n) x e = w n x := by
    apply weakDirectionalDerivative_mollify e ig wg (φ n) x
    intro y hy
    apply hδU
    apply thickening_subset_cthickening δ _
    exact mem_thickening_iff.mpr ⟨x,hx,(Metric.mem_closedBall.mp hy).trans_lt (hφδ n)⟩
  have hF' : Continuous (deriv F) := hF.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hF.continuous.norm.continuousOn
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hF'.norm.continuousOn
  obtain ⟨P,hP⟩ := hψC.exists_bound_of_continuous hψ.continuous
  let D (x : E) := fderiv ℝ ψ x e
  have DC : Continuous D := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
    (hψ.continuous_fderiv (by simp))
  have DK : HasCompactSupport D := hψC.fderiv_apply ℝ e
  have DI : Integrable D μ := DC.integrable_of_hasCompactSupport DK
  have hCD (n : ℕ) : Integrable (fun x ↦ F (v n x)*D x) μ := by
    apply (DI.norm.const_mul (max C 0)).mono'
      ((hF.continuous.comp (vC n).continuous).mul DC).aestronglyMeasurable
    exact Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem _ (vb n x))).trans (le_max_left _ _)) (norm_nonneg _)
  have Y (n : ℕ) : (∫ x, F (v n x)*D x ∂μ) =
      -(∫ x, w n x*(deriv F (v n x)*ψ x) ∂μ) := by
    have hC₁ : ContDiff ℝ 1 (F ∘ v n) := hF.comp ((vC n).of_le (by simp))
    let A (x : E) := fderiv ℝ (F ∘ v n) x e
    have ACont : Continuous A := (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hC₁.continuous_fderiv le_rfl)
    have Z (x : E) : A x*ψ x = w n x*(deriv F (v n x)*ψ x) := by
      by_cases hx : x ∈ tsupport ψ
      · have Da := (hF.differentiable le_rfl (v n x) |>.hasDerivAt).comp_hasFDerivAt x
            (((vC n).differentiable (by simp) x).hasFDerivAt)
        change (fderiv ℝ (F ∘ v n) x) e*ψ x = _
        rw [Da.fderiv]
        simp only [smul_apply,smul_eq_mul,vD n hx]
        ring
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero,mul_zero]
    have h₁ : Integrable (fun x ↦ A x*ψ x) μ :=
      (ACont.mul hψ.continuous).integrable_of_hasCompactSupport (hψC.mul_left)
    have h₂ : Integrable (fun x ↦ F (v n x)*ψ x) μ :=
      ((hF.continuous.comp (vC n).continuous).mul hψ.continuous).integrable_of_hasCompactSupport (hψC.mul_left)
    have III := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ:=μ) h₁ (hCD n) h₂ (hC₁.differentiable le_rfl) (hψ.differentiable (by simp))
    simpa only [A,Z] using III
  have LT : Tendsto (fun n ↦ ∫ x, F (v n x)*D x ∂μ) atTop (𝓝 (∫ x, F (g x)*D x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ max C 0 * ‖D x‖)
      (fun n ↦ (hCD n).aestronglyMeasurable) (DI.norm.const_mul _)
    · intro n
      exact Eventually.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hC (mem_image_of_mem _ (vb n x))).trans (le_max_left _ _)) (norm_nonneg _)
    · filter_upwards [vae] with x hx
      exact ((hF.continuous.tendsto (g x)).comp hx).mul tendsto_const_nhds
  have RT : Tendsto (fun n ↦ ∫ x, w n x*(deriv F (v n x)*ψ x) ∂μ) atTop
      (𝓝 (∫ x, g' x*(deriv F (g x)*ψ x) ∂μ)) := by
    apply tendsto_integral_mul_of_L1_and_bounded_ae ww ig' wL
      (fun n ↦ ((hF'.comp (vC n).continuous).mul hψ.continuous).aestronglyMeasurable)
      ((hF'.aestronglyMeasurable.comp_aemeasurable ig.aestronglyMeasurable.aemeasurable).mul hψ.continuous.aestronglyMeasurable)
      (C := max K 0 * max P 0) (by positivity)
    · intro n
      exact Eventually.of_forall fun x ↦ by
        rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
        exact mul_le_mul ((hK (mem_image_of_mem _ (vb n x))).trans (le_max_left _ _))
          ((hP x).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    · filter_upwards [hb] with x hx
      change |deriv F (g x) * ψ x| ≤ _
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact mul_le_mul ((hK (mem_image_of_mem _ hx)).trans (le_max_left _ _))
        ((hP x).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    · filter_upwards [vae] with x hx
      exact ((hF'.tendsto (g x)).comp hx).mul tendsto_const_nhds
  have W := tendsto_nhds_unique LT (RT.neg.congr (fun n ↦ (Y n).symm))
  convert W using 2
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by ring

#print axioms weakDirectionalDerivative_chain_Icc
end
end WassersteinHarmonicMapUniqueness
