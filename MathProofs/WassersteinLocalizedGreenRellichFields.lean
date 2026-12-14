import MathProofs.WassersteinLocalRellichDivergence

/-! Compact Green and Rellich test fields on a patch need interior
smoothness only near the respective cutoff support. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

def greenTestField (u f : E → ℝ) (x : E) : E :=
  u x • gradient f x - f x • gradient u x

def cutoffRellichField (u χ : E → ℝ) (b : E) (x : E) : E :=
  χ x • sourceRellichField u b x

theorem sourceTraceDivergence_congr_nhds {F G : E → E} {z : E}
    (eq : F =ᶠ[𝓝 z] G) : sourceTraceDivergence F z = sourceTraceDivergence G z := by
  unfold sourceTraceDivergence
  rw [eq.fderiv_eq]

theorem greenTestField_compact {u f : E → ℝ} (fc : HasCompactSupport f) :
    HasCompactSupport (greenTestField u f) := by
  have gfc : HasCompactSupport (gradient f) :=
    (fc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)
  exact (HasCompactSupport.smul_left (f:=u) gfc).sub fc.smul_right

theorem greenTestField_eq_zero_near_off_support {u f : E → ℝ} {x : E} (h : x ∉ tsupport f) :
    greenTestField u f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
  have gy : gradient f y = 0 := by
    unfold gradient
    rw [fderiv_of_notMem_tsupport ℝ hy,map_zero]
  simp [greenTestField,gy,image_eq_zero_of_notMem_tsupport hy]

theorem greenTestField_local_smooth {U : Set E} {u f : E → ℝ} (fs : ContDiff ℝ 2 f)
    (us : ∀ x ∈ U ∩ tsupport f, ContDiffAt ℝ 2 u x) :
    ContDiffOn ℝ 1 (greenTestField u f) U := by
  intro x hx
  by_cases hk : x ∈ tsupport f
  · have s := us x ⟨hx,hk⟩
    have q := fs.contDiffAt (x := x)
    exact (((s.of_le (by norm_num)).smul (gradient_contDiffAt_one_of_two q)).sub
      ((q.of_le (by norm_num)).smul (gradient_contDiffAt_one_of_two s))).contDiffWithinAt
  · exact (contDiffAt_const.congr_of_eventuallyEq (greenTestField_eq_zero_near_off_support hk)).contDiffWithinAt

theorem greenTestField_divergence_on_harmonic {U : Set E} {u f : E → ℝ} (fs : ContDiff ℝ 2 f)
    (us : ∀ x ∈ U ∩ tsupport f, ContDiffAt ℝ 2 u x)
    (harm : ∀ x ∈ U ∩ tsupport f, Δ u x = 0) (x : E) (hx : x ∈ U) :
    sourceTraceDivergence (greenTestField u f) x = u x*Δ f x := by
  by_cases h : x ∈ tsupport f
  · unfold greenTestField
    rw [localized_green_field_divergence (us x ⟨hx,h⟩) fs.contDiffAt,
      harm _ ⟨hx,h⟩,mul_zero,sub_zero]
  · have l : Δ f x = 0 := by
      rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      have hz : iteratedFDeriv ℝ 2 f x = 0 := by
        by_contra hn
        exact h (support_iteratedFDeriv_subset 2 hn)
      simp [hz]
    rw [sourceTraceDivergence_congr_nhds (greenTestField_eq_zero_near_off_support h),l,mul_zero]
    simp [sourceTraceDivergence]

theorem cutoffRellichField_compact {u χ : E → ℝ} (b : E) (cc : HasCompactSupport χ) :
    HasCompactSupport (cutoffRellichField u χ b) := cc.smul_right

theorem cutoffRellichField_eq_zero_near_off_support {u χ : E → ℝ} (b : E)
    {x : E} (h : x ∉ tsupport χ) : cutoffRellichField u χ b =ᶠ[𝓝 x] 0 := by
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h] with y hy
  simp [cutoffRellichField,image_eq_zero_of_notMem_tsupport hy]

theorem cutoffRellichField_local_smooth {U : Set E} {u χ : E → ℝ} (cs : ContDiff ℝ 1 χ)
    (us : ∀ x ∈ U ∩ tsupport χ, ContDiffAt ℝ 2 u x) (b : E) :
    ContDiffOn ℝ 1 (cutoffRellichField u χ b) U := by
  intro x hx
  by_cases hk : x ∈ tsupport χ
  · exact (cs.contDiffAt.smul (rellich_field_contDiffAt_one (us x ⟨hx,hk⟩) b)).contDiffWithinAt
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (cutoffRellichField_eq_zero_near_off_support b hk)).contDiffWithinAt

theorem cutoffRellichField_divergence_on_harmonic {U : Set E} {u χ : E → ℝ} (cs : ContDiff ℝ 1 χ)
    (us : ∀ x ∈ U ∩ tsupport χ, ContDiffAt ℝ 2 u x)
    (harm : ∀ x ∈ U ∩ tsupport χ, Δ u x = 0) (b : E) (x : E) (hx : x ∈ U) :
    sourceTraceDivergence (cutoffRellichField u χ b) x =
      fderiv ℝ χ x (sourceRellichField u b x) := by
  by_cases h : x ∈ tsupport χ
  · unfold cutoffRellichField
    rw [localized_rellich_field_divergence (us x ⟨hx,h⟩)
      (cs.differentiable le_rfl x),harm _ ⟨hx,h⟩,mul_zero,sub_zero]
  · rw [sourceTraceDivergence_congr_nhds (cutoffRellichField_eq_zero_near_off_support b h),
      fderiv_of_notMem_tsupport ℝ h]
    simp [sourceTraceDivergence]

theorem cutoffRellichField_divergence_norm {U : Set E} {u χ : E → ℝ} (cs : ContDiff ℝ 1 χ)
    (us : ∀ x ∈ U ∩ tsupport χ, ContDiffAt ℝ 2 u x)
    (harm : ∀ x ∈ U ∩ tsupport χ, Δ u x = 0) (b : E) (x : E) (hx : x ∈ U) :
    ‖sourceTraceDivergence (cutoffRellichField u χ b) x‖ ≤
      3*‖b‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2 := by
  rw [cutoffRellichField_divergence_on_harmonic cs us harm b x hx]
  refine ((fderiv ℝ χ x).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (sourceRellichField_norm_le u b x) (norm_nonneg _)).trans_eq ?_)
  ring

#print axioms greenTestField_divergence_on_harmonic
#print axioms cutoffRellichField_divergence_norm
end
end WassersteinHarmonicMapUniqueness
