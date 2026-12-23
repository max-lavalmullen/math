import MathProofs.WassersteinJointKernelTests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Smooth compact test functions and their differentials have the
uniform bounds needed for the averaged transport dual. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
section Smooth
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem compact_smooth_uniform_bounds {f : X → Z} (sm : ContDiff ℝ ∞ f) (cp : HasCompactSupport f) :
    ∃ B : ℝ≥0, (∀ x, ‖f x‖ ≤ B) ∧ (∀ x, ‖fderiv ℝ f x‖ ≤ B) ∧
      LipschitzWith B f ∧ LipschitzWith B (fderiv ℝ f) := by
  have sd : ContDiff ℝ ∞ (fderiv ℝ f) := sm.fderiv_right (by simp)
  obtain ⟨U,bu⟩ := sm.continuous.bounded_above_of_compact_support cp
  obtain ⟨V,bv⟩ := sd.continuous.bounded_above_of_compact_support (cp.fderiv ℝ)
  obtain ⟨W,bw⟩ := (sd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((cp.fderiv ℝ).fderiv ℝ)
  let B : ℝ≥0 := ⟨max 0 (max U (max V W)), le_max_left _ _⟩
  have uB : U ≤ (B:ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have vB : V ≤ (B:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have wB : W ≤ (B:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨B,fun x ↦ (bu x).trans uB,fun x ↦ (bv x).trans vB,
    lipschitzWith_of_nnnorm_fderiv_le (sm.differentiable (by simp)) (fun x ↦ (bv x).trans vB),
    lipschitzWith_of_nnnorm_fderiv_le (sd.differentiable (by simp)) (fun x ↦ (bw x).trans wB)⟩
theorem taylor_of_lipschitz_fderiv {f : X → ℝ} (df : Differentiable ℝ f)
    {L : ℝ≥0} (lip : LipschitzWith L (fderiv ℝ f)) (u v : X) :
    f v-f u-fderiv ℝ f u (v-u) ≤ (L:ℝ)*‖v-u‖^2 := by
  let ζ (t : ℝ) := u+t • (v-u)
  let g (t : ℝ) := f (ζ t)-t*(fderiv ℝ f u (v-u))
  have der (t : ℝ) :
      HasDerivAt g ((fderiv ℝ f (ζ t)-fderiv ℝ f u) (v-u)) t := by
    have dz : HasDerivAt ζ (v-u) t := by
      simpa [ζ] using ((hasDerivAt_id t).smul_const (v-u)).const_add u
    have a := (df (ζ t)).hasFDerivAt.comp_hasDerivAt t dz
    have b := (hasDerivAt_id t).mul_const (fderiv ℝ f u (v-u))
    simpa only [ContinuousLinearMap.sub_apply,one_mul] using a.sub b
  have B (t : ℝ) (ht : t ∈ Ico 0 1) :
      ‖(fderiv ℝ f (ζ t)-fderiv ℝ f u) (v-u)‖ ≤ (L:ℝ)*‖v-u‖^2 := by
    have h := lip.dist_le_mul (ζ t) u
    rw [dist_eq_norm,dist_eq_norm,show ζ t-u = t • (v-u) by dsimp [ζ]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at h
    calc
      _ ≤ ‖fderiv ℝ f (ζ t)-fderiv ℝ f u‖*‖v-u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((L:ℝ)*(t*‖v-u‖))*‖v-u‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ ≤ _ := by
        have h' := mul_nonneg (sub_nonneg.mpr ht.2.le) (mul_nonneg L.coe_nonneg (sq_nonneg ‖v-u‖))
        nlinarith
  have b := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ ↦ (der t).hasDerivWithinAt) B
  have hh : f v-fderiv ℝ f u (v-u)-f u ≤ (L:ℝ)*‖v-u‖^2 := by
    have t := (le_abs_self (g 1-g 0)).trans (by simpa only [Real.norm_eq_abs, mul_one] using b)
    simpa only [g,ζ,zero_smul,one_smul,add_zero,add_sub_cancel,zero_mul,one_mul,sub_zero] using t
  linarith

#print axioms taylor_of_lipschitz_fderiv
end Smooth

variable {d : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
local notation "X" => SourceEuclidean d

theorem lipschitz_finite_weighted_sum {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (F : Fin d → X×Y → T) (b : Fin d → ℝ≥0) (z : X)
    (Zi : ∀ i, |z i| ≤ 1) (L : ∀ i, LipschitzWith (b i) (F i)) :
    LipschitzWith (∑ i, b i) (fun p ↦ ∑ i, z i • F i p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm,← Finset.sum_sub_distrib,← smul_sub]
  calc
    _ ≤ ∑ i, ‖z i • (F i x-F i y)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (b i:ℝ)*‖x-y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ 1*‖F i x-F i y‖ := mul_le_mul_of_nonneg_right (Zi i) (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul,dist_eq_norm] using (L i).dist_le_mul x y
    _ = _ := by simp [Finset.sum_mul]

theorem kernelJoint_smooth_uniform_bounds (φ : Fin d → X×Y → ℝ)
    (sm : ∀ i, ContDiff ℝ ∞ (φ i)) (cp : ∀ i, HasCompactSupport (φ i)) :
    ∃ B : ℝ≥0, ∀ z ∈ sourceBall d, (∀ p, ‖kernelJointDirectionalTest φ z p‖ ≤ B) ∧
      LipschitzWith B (kernelJointDirectionalTest φ z) ∧
      LipschitzWith B (fderiv ℝ (kernelJointDirectionalTest φ z)) := by
  choose b bf _ bl bL using fun i ↦ compact_smooth_uniform_bounds (sm i) (cp i)
  let B := ∑ i, b i
  refine ⟨B,?_⟩
  intro z hz
  have Z : ‖z‖ ≤ (1:ℝ) := by simpa only [sourceBall,Metric.mem_closedBall,dist_zero_right] using hz
  have Zi (i : Fin d) : |z i| ≤ 1 := by
    refine (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp ?_
    rw [sq_abs]
    calc
      _ ≤ ∑ j, ‖z j‖^2 := by
        rw [← sq_abs (z i),← Real.norm_eq_abs]
        exact Finset.single_le_sum (f:=fun j ↦ ‖z j‖^2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = ‖z‖^2 := (EuclideanSpace.norm_sq_eq z).symm
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg z) Z 2
  have D (p : X×Y) : fderiv ℝ (kernelJointDirectionalTest φ z) p =
      ∑ i, z i • fderiv ℝ (φ i) p :=
    (kernelJointDirectionalTest_hasFDerivAt (fun i p ↦ ((sm i).differentiable (by simp) p).hasFDerivAt)
      z p).fderiv
  refine ⟨?_,?_,?_⟩
  · intro p
    unfold kernelJointDirectionalTest
    refine (norm_sum_le _ _).trans ?_
    simp only [B,NNReal.coe_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Real.norm_eq_abs (z i)]
    exact (mul_le_mul_of_nonneg_right (Zi i) (norm_nonneg _)).trans (by simpa only [one_mul] using bf i p)
  · simpa only [kernelJointDirectionalTest,smul_eq_mul] using lipschitz_finite_weighted_sum φ b z Zi bl
  · rw [show fderiv ℝ (kernelJointDirectionalTest φ z) = _ from funext D]
    exact lipschitz_finite_weighted_sum (fun i ↦ fderiv ℝ (φ i)) b z Zi bL

#print axioms compact_smooth_uniform_bounds
#print axioms kernelJoint_smooth_uniform_bounds
end
end WassersteinHarmonicMapUniqueness
