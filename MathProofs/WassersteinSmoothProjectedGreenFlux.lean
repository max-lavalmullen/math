import MathProofs.WassersteinRellichSmoothEpigraph

/-! Green's identity on a smooth coordinate epigraph. Our canonical
positive Green function represents harmonic measure with a minus
outward derivative. The right side uses projected base measure and the
unnormalized outward normal, so no surface Jacobian is missing. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem sourceTraceDivergence_sub {n : ℕ} {F G : SourceEuclidean n → SourceEuclidean n}
    {x : SourceEuclidean n} (f : DifferentiableAt ℝ F x) (g : DifferentiableAt ℝ G x) :
    sourceTraceDivergence (fun z ↦ F z - G z) x =
      sourceTraceDivergence F x - sourceTraceDivergence G x := by
  unfold sourceTraceDivergence
  rw [fderiv_fun_sub f g]
  simp only [ContinuousLinearMap.sub_apply,inner_sub_left,Finset.sum_sub_distrib]

theorem sourceGradient_contDiff_one {n : ℕ} {u : SourceEuclidean n → ℝ}
    (uS : ContDiff ℝ 2 u) : ContDiff ℝ 1 (gradient u) :=
  (InnerProductSpace.toDual ℝ (SourceEuclidean n)).symm.toContinuousLinearEquiv.contDiff.comp
    (uS.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2))

variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1500000 in
theorem smooth_epigraph_green_projected_test (i : Fin (d+1))
    {g : X → ℝ} {u f : E → ℝ} (gs : ContDiff ℝ 2 g)
    (us : ContDiff ℝ 2 u) (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f)
    (zero_graph : ∀ y : X, u (rellichGraphPoint i g y) = 0)
    (harm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport f, Δ u z = 0) :
    (∫ z in rellichSmoothEpigraph i g, u z*Δ f z ∂ℒ) =
      ∫ x : X, f (rellichGraphPoint i g x) *
        (-inner ℝ (gradient u (rellichGraphPoint i g x)) (rellichGraphOutward i g x)) := by
  let D := rellichSmoothEpigraph i g
  let F₁ (z : E) := u z • gradient f z
  let F₂ (z : E) := f z • gradient u z
  let F (z : E) := F₁ z - F₂ z
  have Gu := sourceGradient_contDiff_one us
  have Gf := sourceGradient_contDiff_one fs
  have F₁s : ContDiff ℝ 1 F₁ := (us.of_le (by norm_num)).smul Gf
  have F₂s : ContDiff ℝ 1 F₂ := (fs.of_le (by norm_num)).smul Gu
  have F₁c : HasCompactSupport F₁ :=
    HasCompactSupport.smul_left (f:=u) ((fc.fderiv ℝ).comp_left (g:=(InnerProductSpace.toDual ℝ E).symm)
        (map_zero _))
  have F₂c : HasCompactSupport F₂ := fc.smul_right
  have I := rellichVerticalSplit_divergence_epigraph i gs (F₁s.sub F₂s) (F₁c.sub F₂c)
  change (∫ z in D, sourceTraceDivergence F z ∂ℒ) =
      (∫ x : X, inner ℝ (F (rellichGraphPoint i g x)) (rellichGraphOutward i g x)) at I
  have b (x : X) : inner ℝ (F (rellichGraphPoint i g x)) (rellichGraphOutward i g x) =
      f (rellichGraphPoint i g x) *
        (-inner ℝ (gradient u (rellichGraphPoint i g x)) (rellichGraphOutward i g x)) := by
    simp [F,F₁,F₂,zero_graph,real_inner_smul_left,inner_sub_left]
  simp_rw [b] at I
  rw [← I]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ((isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous).measurableSet] with z hz
  have hz' : z ∈ D := hz
  have dF : f z*Δ u z = 0 := by
    by_cases h : z ∈ tsupport f
    · rw [harm z ⟨hz',h⟩,mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h,zero_mul]
  have du := us.differentiable (by norm_num) z
  have df := fs.differentiable (by norm_num) z
  unfold F
  rw [sourceTraceDivergence_sub (F₁s.differentiable le_rfl z) (F₂s.differentiable le_rfl z)]
  unfold F₁ F₂
  rw [sourceTraceDivergence_smul du (Gf.differentiable le_rfl z),
    sourceTraceDivergence_smul df (Gu.differentiable le_rfl z),
    sourceGradient_traceDivergence fs.contDiffAt, sourceGradient_traceDivergence us.contDiffAt,
    dF, ← gradient_inner_eq_fderiv, ← gradient_inner_eq_fderiv,
    real_inner_comm (gradient f z) (gradient u z)]
  ring

#print axioms smooth_epigraph_green_projected_test
end
end WassersteinHarmonicMapUniqueness
