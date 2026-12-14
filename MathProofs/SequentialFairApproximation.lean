import MathProofs.SequentialFairGaussianTests
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.RealDeriv

/-! Lift the Fourier test convergence to arbitrary real compact continuous
tests by polynomial approximation with a genuinely smooth cutoff. -/
open scoped Topology ContDiff
open MeasureTheory ProbabilityTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def supportedSmoothSchwartz (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    SchwartzMap ℝ ℂ where
  toFun := f
  smooth' := hs
  decay' k n := by
    have hm := hc.iteratedFDeriv (𝕜 := ℝ) n
    have hp : HasCompactSupport (fun x : ℝ ↦ ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) := hm.norm.mul_left
    have hC : Continuous (fun x : ℝ ↦ ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖) :=
      (continuous_norm.pow k).mul ((hs.continuous_iteratedFDeriv (mod_cast le_top)).norm)
    obtain ⟨C,hC⟩ := hC.bounded_above_of_compact_support hp
    exact ⟨C,fun x ↦ (le_abs_self _).trans (hC x)⟩

theorem exists_schwartz_approx_cutoff (f : ℝ → ℝ) (hf : Continuous f)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x : ℝ,
      ‖g x - (f x : ℂ)‖ ≤ ε + if R ≤ |x| then |f x| else 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨R,R+1,hR,by linarith⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-(R+1)) (R+1) f hf.continuousOn ε hε
  let F (x : ℝ) : ℂ := (b x * p.eval x : ℝ)
  have hsP : ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by
    clear hp
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial n a => simpa only [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)
  have hs : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp (b.contDiff.mul hsP)
  have hC : HasCompactSupport F := by
    exact (b.hasCompactSupport.mul_right (f' := fun x ↦ p.eval x)).comp_left
      (g := Complex.ofReal) Complex.ofReal_zero
  refine ⟨supportedSmoothSchwartz F hs hC, fun x ↦ ?_⟩
  change ‖((b x * p.eval x : ℝ):ℂ) - (f x:ℂ)‖ ≤ _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hB₁ : 0 ≤ b x := b.nonneg
  have hB₂ : b x ≤ 1 := b.le_one
  have hDist : dist x (0:ℝ) = |x| := by rw [Real.dist_eq,sub_zero]
  by_cases hout : R+1 ≤ |x|
  · have hz : b x = 0 := b.zero_of_le_dist (by simpa only [hDist] using hout)
    rw [hz,zero_mul,zero_sub,abs_neg,if_pos (by linarith : R ≤ |x|)]
    linarith
  have hin : x ∈ Icc (-(R+1)) (R+1) := abs_le.mp (le_of_lt (lt_of_not_ge hout))
  have hnom : |b x * (p.eval x - f x)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg hB₁]
    exact (mul_le_mul_of_nonneg_right hB₂ (abs_nonneg _)).trans (by simpa using (hp x hin).le)
  have hRest : |(b x-1)*f x| ≤ if R ≤ |x| then |f x| else 0 := by
    by_cases hband : R ≤ |x|
    · rw [if_pos hband, abs_mul,abs_of_nonpos (sub_nonpos.mpr hB₂)]
      exact (mul_le_mul_of_nonneg_right (show -(b x-1) ≤ 1 by linarith) (abs_nonneg _)).trans_eq (one_mul _)
    · have hz : b x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,hDist]
        exact (lt_of_not_ge hband).le)
      simp [hband,hz]
  calc
    _ = |b x * (p.eval x - f x) + (b x-1)*f x| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hnom hRest)

theorem exists_schwartz_uniform_compact (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, ‖g x - (f x : ℂ)‖ ≤ ε := by
  obtain ⟨C,hC⟩ := hc.isCompact.bddAbove_image continuous_abs.continuousOn
  let R := |C|+1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨g,hg⟩ := exists_schwartz_approx_cutoff f hf hR hε
  refine ⟨g,fun x ↦ (hg x).trans ?_⟩
  by_cases hx : R ≤ |x|
  · have hC' : C < R := by dsimp [R]; linarith [le_abs_self C]
    have hz : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' ↦
      (not_le_of_gt (hC'.trans_le hx)) (hC (mem_image_of_mem _ hx')))
    simp [hx,hz]
  · simp [hx]

private theorem integral_compactApprox_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {g : SchwartzMap ℝ ℂ} {ε : ℝ} (hg : ∀ x, ‖g x - (f x : ℂ)‖ ≤ ε) :
    ‖(∫ x, g x ∂μ) - (∫ x, (f x : ℂ) ∂μ)‖ ≤ ε := by
  have hi : Integrable (fun x ↦ (f x : ℂ)) μ :=
    (Complex.continuous_ofReal.comp hf).integrable_of_hasCompactSupport
      (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  rw [← integral_sub (g.integrable (μ := μ)) hi]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hg)

theorem fairLaw_integral_compactContinuous_complex {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t : ℕ ↦ ∫ x, (f x : ℂ) ∂fairLaw t) atTop
      (𝓝 (∫ x, (f x : ℂ) ∂gaussianReal 0 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g,hg⟩ := exists_schwartz_uniform_compact f hf hc (show 0 < ε/4 by positivity)
  have H := (Metric.tendsto_nhds.mp (fairLaw_integral_schwartz g)) (ε/4) (by positivity)
  filter_upwards [H] with t ht
  have H₁ := integral_compactApprox_bound (fairLaw t) hf hc hg
  have H₂ := integral_compactApprox_bound (gaussianReal 0 1) hf hc hg
  let a := ∫ x, (f x : ℂ) ∂fairLaw t
  let b := ∫ x, g x ∂fairLaw t
  let c := ∫ x, g x ∂gaussianReal 0 1
  let d := ∫ x, (f x : ℂ) ∂gaussianReal 0 1
  change dist a d < ε
  have hab : dist a b ≤ ε/4 := by rw [dist_comm a b,dist_eq_norm]; exact H₁
  have hcd : dist c d ≤ ε/4 := by rw [dist_eq_norm]; exact H₂
  have hbc : dist b c < ε/4 := ht
  have H₃ := dist_triangle a b d
  have H₄ := dist_triangle b c d
  linarith

#print axioms exists_schwartz_uniform_compact
#print axioms fairLaw_integral_compactContinuous_complex
end
end MathProofs.SequentialRobustLearning
