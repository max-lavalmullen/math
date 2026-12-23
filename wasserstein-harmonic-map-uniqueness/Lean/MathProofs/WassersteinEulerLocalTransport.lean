import MathProofs.WassersteinEulerProbabilityTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! One-step consistency for the true weak transport law and the frozen
Euler pushforward, with an explicit second-order local defect. -/
open MeasureTheory Set Filter Function
open scoped ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem euler_frozen_flux_test_bound {f : E → ℝ} (fs : ContDiff ℝ 2 f)
    (fc : HasCompactSupport f) {w : E → E} (ws : ContDiff ℝ 1 w)
    {A B L M : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hA : ∀ x, ‖fderiv ℝ f x‖ ≤ A)
    (hB : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (hL : ∀ x, ‖fderiv ℝ w x‖ ≤ L) (hM : ∀ x, ‖w x‖ ≤ M) :
    let ψ (x : E) := fderiv ℝ f x (w x)
    ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ ∀ x, ‖fderiv ℝ ψ x‖ ≤ B*M+A*L := by
  intro ψ
  have F : ContDiff ℝ 1 (fderiv ℝ f) := fs.fderiv_right (by norm_num)
  have hψ : ContDiff ℝ 1 ψ := F.clm_apply ws
  have cψ : HasCompactSupport ψ := by
    apply (fc.fderiv ℝ).mono'
    intro x hx
    by_contra hn
    have z : fderiv ℝ f x = 0 := by
      by_contra ht
      exact hn (subset_closure ht)
    exact hx (by simp [ψ,z])
  refine ⟨hψ,cψ,fun x ↦ ?_⟩
  have hF := (F.differentiable_one x).hasFDerivAt
  have hw := (ws.differentiable_one x).hasFDerivAt
  have h := (hF.clm_apply hw).fderiv
  change ‖fderiv ℝ (fun x ↦ fderiv ℝ f x (w x)) x‖ ≤ _
  rw [h]
  apply ContinuousLinearMap.opNorm_le_bound
  · have L0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    positivity
  intro z
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  have d0 := (fderiv ℝ (fderiv ℝ f) x).le_opNorm z
  have d1 := (fderiv ℝ w x).le_opNorm z
  have h0 : ‖(fderiv ℝ (fderiv ℝ f) x z) (w x)‖ ≤ (B*M)*‖z‖ := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) x z‖*‖w x‖ := (fderiv ℝ (fderiv ℝ f) x z).le_opNorm _
      _ ≤ (B*‖z‖)*M := mul_le_mul
        (d0.trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))) (hM x) (norm_nonneg _)
        (mul_nonneg B0 (norm_nonneg _))
      _ = _ := by ring
  have h1 : ‖fderiv ℝ f x (fderiv ℝ w x z)‖ ≤ (A*L)*‖z‖ := by
    calc
      _ ≤ ‖fderiv ℝ f x‖*‖fderiv ℝ w x z‖ := (fderiv ℝ f x).le_opNorm _
      _ ≤ A*(L*‖z‖) :=
        mul_le_mul (hA x) (d1.trans (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _)))
          (norm_nonneg _) A0
      _ = _ := by ring
  exact ((norm_add_le _ _).trans (add_le_add h1 h0)).trans_eq (by ring)

theorem euler_local_consistency_from_weak_laws
    (μ : ℝ → Measure E) {V : ℝ → E → E} {h M A B L werr : ℝ}
    (hh : 0 ≤ h) (pμ : ∀ t ∈ Icc 0 h, IsProbabilityMeasure (μ t))
    (V1 : ∀ t, ContDiff ℝ 1 (V t))
    (mV : ∀ t ∈ Icc 0 h, ∀ x, ‖V t x‖ ≤ M)
    (dV : ∀ x, ‖fderiv ℝ (V 0) x‖ ≤ L)
    (tV : ∀ t ∈ Icc 0 h, ∀ x, ‖V t x-V 0 x‖ ≤ werr)
    (weak : ∀ g : E → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ t ∈ Icc 0 h,
      HasDerivAt (fun s ↦ ∫ x, g x ∂μ s) (∫ x, fderiv ℝ g x (V t x) ∂μ t) t)
    {f : E → ℝ} (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hA : ∀ x, ‖fderiv ℝ f x‖ ≤ A) (hB : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B)
    (iq : IntervalIntegrable (fun t ↦ ∫ x, fderiv ℝ f x (V t x) ∂μ t) volume 0 h) :
    |(∫ x, f x ∂μ h)-(∫ x, f (x+h • V 0 x) ∂μ 0)| ≤
      A*werr*h+(B*M^2+A*L*M/2)*h^2 := by
  have F1 : ContDiff ℝ 1 f := fs.of_le (by norm_num)
  let ψ (x : E) := fderiv ℝ f x (V 0 x)
  let q (t : ℝ) := ∫ x, fderiv ℝ f x (V t x) ∂μ t
  have h0 : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl,hh⟩
  have ph (t) (ht : t ∈ Icc 0 h) : IsProbabilityMeasure (μ t) := pμ t ht
  have M0 : 0 ≤ M := (norm_nonneg _).trans (mV 0 h0 0)
  obtain ⟨ψs,ψc,dψ⟩ :=
    euler_frozen_flux_test_bound fs fc (V1 0) A0 B0 hA hB dV (mV 0 h0)
  have F2 : ContDiff ℝ 1 (fderiv ℝ f) := fs.fderiv_right (by norm_num)
  have lips (x y : E) : ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (fun z _ ↦ F2.differentiable_one z) (fun z _ ↦ hB z) convex_univ (mem_univ x) (mem_univ y)
  have iFlux (t : ℝ) (ht : t ∈ Icc 0 h) :
      Integrable (fun x ↦ fderiv ℝ f x (V t x)) (μ t) := by
    letI := ph t ht
    exact Integrable.of_bound (F2.continuous.clm_apply (V1 t).continuous).aestronglyMeasurable
      (A*M) (ae_of_all _ fun x ↦ ((fderiv ℝ f x).le_opNorm _).trans
        (mul_le_mul (hA x) (mV t ht x) (norm_nonneg _) A0))
  have ψbound (t : ℝ) (ht : t ∈ Ico 0 h) :
      ‖∫ x, fderiv ℝ ψ x (V t x) ∂μ t‖ ≤ M*(B*M+A*L) := by
    letI := ph t ⟨ht.1,ht.2.le⟩
    simpa [measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ:=μ t) (f:=fun x ↦ fderiv ℝ ψ x (V t x))
      (ae_of_all _ fun x ↦ by
        refine ((fderiv ℝ ψ x).le_opNorm _).trans ?_
        have hn : 0 ≤ B*M+A*L := (norm_nonneg _).trans (dψ 0)
        exact (mul_le_mul (dψ x) (mV t ⟨ht.1,ht.2.le⟩ x) (norm_nonneg _) hn).trans_eq (mul_comm _ _)))
  have Wψ (t) (ht : t ∈ Icc 0 h) :
      ‖(∫ x, ψ x ∂μ t)-(∫ x, ψ x ∂μ 0)‖ ≤ M*(B*M+A*L)*t := by
    have R := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (weak ψ ψs ψc s hs).hasDerivWithinAt) ψbound t ht
    simpa only [sub_zero] using R
  have Q (t) (ht : t ∈ Icc 0 h) : |q t-q 0| ≤ A*werr+(M*(B*M+A*L))*t := by
    letI := ph t ht
    have normFlux : ‖q t-(∫ x, ψ x ∂μ t)‖ ≤ A*werr := by
      change ‖(∫ x, fderiv ℝ f x (V t x) ∂μ t)-(∫ x, fderiv ℝ f x (V 0 x) ∂μ t)‖ ≤ _
      have int0 : Integrable (fun x ↦ fderiv ℝ f x (V 0 x)) (μ t) :=
        Integrable.of_bound (F2.continuous.clm_apply (V1 0).continuous).aestronglyMeasurable
          (A*M) (ae_of_all _ fun x ↦ ((fderiv ℝ f x).le_opNorm _).trans
            (mul_le_mul (hA x) (mV 0 h0 x) (norm_nonneg _) A0))
      rw [← integral_sub (iFlux t ht) int0]
      simpa [measureReal_def] using
        (norm_integral_le_of_norm_le_const (μ:=μ t)
          (f:=fun x ↦ fderiv ℝ f x (V t x)-fderiv ℝ f x (V 0 x))
          (ae_of_all _ fun x ↦ by
            change ‖fderiv ℝ f x (V t x)-fderiv ℝ f x (V 0 x)‖ ≤ A*werr
            rw [← map_sub]
            exact ((fderiv ℝ f x).le_opNorm _).trans
              (mul_le_mul (hA x) (tV t ht x) (norm_nonneg _) A0)))
    rw [← Real.norm_eq_abs]
    change ‖q t-(∫ x, ψ x ∂μ 0)‖ ≤ _
    calc
      _ = ‖(q t-(∫ x, ψ x ∂μ t))+((∫ x, ψ x ∂μ t)-(∫ x, ψ x ∂μ 0))‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add normFlux (Wψ t ht))
  letI := ph 0 h0
  have N := frozen_euler_probability_taylor (μ 0) F1 fc (V1 0).continuous (mV 0 h0) B0 hh lips
  have W := euler_local_weak_defect hh iq Q N
  have In : (∫ t in 0..h, q t) =
      (∫ x, f x ∂μ h)-(∫ x, f x ∂μ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ weak f F1 fc t (by simpa [uIcc_of_le hh] using ht)) iq
  rw [In] at W
  convert W using 1 <;> ring_nf

#print axioms euler_frozen_flux_test_bound
#print axioms euler_local_consistency_from_weak_laws
end
end WassersteinHarmonicMapUniqueness
