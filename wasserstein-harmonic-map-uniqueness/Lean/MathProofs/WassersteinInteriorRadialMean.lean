import MathProofs.WassersteinRadialKernelSupport
import MathProofs.WassersteinDistributionalLaplace
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Integration of the exact scale identity on a compact interior
collar. The radial averages actually become independent of radius. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def interiorRadialAverage (u : E → ℝ) (c : E) (r : ℝ) : ℝ :=
  ∫ y, u y * radialKernelScale r (y-c)

set_option maxHeartbeats 900000 in
theorem interiorRadialAverage_hasDerivAt {Ω : Set E} {u : E → ℝ} {G : E → E}
    (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ x, inner ℝ (G x) (gradient η x)) = 0)
    (c : E) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : Metric.closedBall c R ⊆ Ω) :
    HasDerivAt (interiorRadialAverage u c) 0 r := by
  let B := Metric.closedBall c R
  let ν := (ℒ).restrict B
  let ε := min (r/2) ((R-r)/2)
  have εp : 0 < ε := lt_min (by linarith) (by linarith)
  have incl (s : ℝ) (h : s ∈ Metric.ball r ε) : r/2 ≤ s ∧ s < R := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [min_le_left (r/2) ((R-r)/2),h.1],
      by linarith [min_le_right (r/2) ((R-r)/2),h.2]⟩
  let p (s : ℝ) (y : E) := u y * radialKernelScale s (y-c)
  let l (s : ℝ) (y : E) := u y * (-(Δ (radialPrimitiveScale s) (y-c)))
  let T := Icc (r/2) R ×ˢ B
  have Tc : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hT : T ⊆ Ioi (0:ℝ) ×ˢ (univ : Set E) := by
    intro x hx
    have H : r/2 ≤ x.1 := hx.1.1
    exact ⟨show 0 < x.1 by linarith,mem_univ _⟩
  obtain ⟨C, hC⟩ := Tc.exists_bound_of_continuousOn
    ((radialLaplacian_continuousOn c).mono hT)
  have hU : Integrable u ν :=
    (mu.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall _ _)
  have p_meas (s : ℝ) : AEStronglyMeasurable (p s) ν :=
    hU.aestronglyMeasurable.mul
      (((radialKernelScale_continuous s).comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
  have l_meas : AEStronglyMeasurable (l r) ν := by
    let X : E → E := fun y ↦ r⁻¹ • (y-c)
    let a := r ^ (-(d:ℤ)) * r⁻¹
    have cX : Continuous X := continuous_const.smul (continuous_id.sub continuous_const)
    have hK : Continuous (fun y ↦ harmonicRadialKernel (X y)) :=
      harmonicRadialKernel_smooth.continuous.comp cX
    have hD : Continuous (fun y ↦ fderiv ℝ harmonicRadialKernel (X y) (X y)) :=
      ((harmonicRadialKernel_smooth.continuous_fderiv (by simp)).comp cX).clm_apply cX
    have w : (fun y : E ↦ -(Δ (radialPrimitiveScale r) (y-c))) =
        (fun y : E ↦ -(a * ((d:ℝ)*harmonicRadialKernel (X y) +
          fderiv ℝ harmonicRadialKernel (X y) (X y)))) :=
      funext (fun y ↦ congrArg Neg.neg (radial_primitive_scale_laplacian hr.ne' (y-c)))
    have mN : AEStronglyMeasurable (fun y : E ↦ -(Δ (radialPrimitiveScale r) (y-c))) ν := by
      rw [w]
      exact ((continuous_const (y:=a)).mul
        (((continuous_const (y:=(d:ℝ))).mul hK).add hD)).neg.aestronglyMeasurable
    exact hU.aestronglyMeasurable.mul mN
  have ip : Integrable (p r) ν := by
    obtain ⟨D,bD⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
      (((radialKernelScale_continuous r).comp (continuous_id.sub continuous_const)).continuousOn)
    apply (hU.norm.const_mul D).mono' (p_meas r)
    filter_upwards [ae_restrict_mem (μ:=ℒ) Metric.isClosed_closedBall.measurableSet] with y hy
    simp only [p,norm_mul]
    exact (mul_le_mul_of_nonneg_left (bD y hy) (norm_nonneg _)).trans (by rw [mul_comm])
  have bound : ∀ᵐ y ∂ν, ∀ s ∈ Metric.ball r ε, ‖l s y‖ ≤ C * ‖u y‖ := by
    filter_upwards [ae_restrict_mem (μ:=ℒ) Metric.isClosed_closedBall.measurableSet] with y hy
    intro s sa
    have v := incl s sa
    have h := hC (s,y) ⟨⟨v.1,v.2.le⟩,hy⟩
    simp only [l,norm_mul,Pi.neg_apply,norm_neg]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (by rw [mul_comm])
  have der : ∀ᵐ y ∂ν, ∀ s ∈ Metric.ball r ε, HasDerivAt (fun a ↦ p a y) (l s y) s :=
    Eventually.of_forall (fun y s hy ↦
      (radial_kernel_scale_derivative (show 0 < s by linarith [(incl s hy).1]) (y-c)).const_mul _)
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le εp
    (Eventually.of_forall p_meas) ip l_meas bound (hU.norm.const_mul C) der).2
  have Z : (∫ y, l r y ∂ν) = 0 := by
    let ψ := fun y : E ↦ radialPrimitiveScale r (y-c)
    have S : tsupport ψ ⊆ Metric.closedBall c r := radialPrimitiveScale_support hr c
    have sm : ContDiff ℝ ∞ ψ := (smooth_radial_primitive_scale r).comp (contDiff_id.sub contDiff_const)
    have cp : HasCompactSupport ψ :=
      (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _) S
    have Z0 := weak_harmonic_annihilates_laplace mu mg Gm weak harm sm cp
      (S.trans ((Metric.closedBall_subset_closedBall hR.le).trans hs))
    have van : ∀ᵐ y ∂ℒ, y ∉ B → l r y = 0 :=
      Eventually.of_forall (fun y hy ↦ by
        have h : R < ‖y-c‖ := by simpa [B,Metric.mem_closedBall,dist_eq_norm,not_le] using hy
        simp only [l,Pi.neg_apply,radialLaplacianScale_zero hr (hR.trans h),neg_zero,mul_zero])
    change (∫ y in B, l r y) = 0
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero van]
    have T (y : E) : l r y = -(u y * Δ ψ y) := by
      simp only [l,Pi.neg_apply,ψ,laplacian_translated_test,mul_neg]
    simp_rw [T,integral_neg,Z0,neg_zero]
  rw [Z] at D
  refine D.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds r εp] with s se
  have v := incl s se
  have sp : 0 < s := by linarith [v.1]
  have van : ∀ᵐ y ∂ℒ, y ∉ B → p s y = 0 :=
    Eventually.of_forall (fun y hy ↦ by
      have h : R < ‖y-c‖ := by simpa [B,Metric.mem_closedBall,dist_eq_norm,not_le] using hy
      simp [p,radialKernelScale_zero sp (v.2.trans h).le])
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero van).symm

theorem interiorRadialAverage_constant {Ω : Set E} {u : E → ℝ} {G : E → E}
    (mu : MemLp u 2 ℒ) (mg : MemLp G 2 ℒ) (Gm : Measurable G)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z u (directionGrad G z))
    (harm : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ x, inner ℝ (G x) (gradient η x)) = 0)
    (c : E) {R : ℝ} (hs : Metric.closedBall c R ⊆ Ω)
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) R) (hb : b ∈ Ioo (0:ℝ) R) :
    interiorRadialAverage u c a = interiorRadialAverage u c b := by
  have H (s : ℝ) (h : s ∈ Ioo (0:ℝ) R) := interiorRadialAverage_hasDerivAt mu mg Gm weak harm c h.1 h.2 hs
  have J : (Ioo (0:ℝ) R).EqOn (interiorRadialAverage u c)
      (fun _ ↦ interiorRadialAverage u c a) := by
    refine isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (0:ℝ) R).isPreconnected
      (fun s h ↦ (H s h).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _) ?_ ha rfl
    intro s h
    rw [(H s h).deriv, deriv_const]
  exact (J hb).symm

#print axioms interiorRadialAverage_hasDerivAt
#print axioms interiorRadialAverage_constant
end
end WassersteinHarmonicMapUniqueness
