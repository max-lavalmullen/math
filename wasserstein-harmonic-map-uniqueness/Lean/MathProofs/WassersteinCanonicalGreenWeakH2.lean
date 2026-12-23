import MathProofs.WassersteinCanonicalGreenTangentialH2
import MathProofs.WassersteinGraphWeakH2NormalComponent
import MathProofs.WassersteinChartSlopeRegularity
import MathProofs.WassersteinHarmonicLiftTrace

/-! Canonical Green, in a smooth boundary chart with bounded slope and
Lipschitz first derivative, has every weak second derivative in L² on a
smaller open half-cap. This is not a C² extension across the graph. -/
open Set Filter Metric MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

set_option maxHeartbeats 2300000 in
theorem canonicalGreen_flattened_weak_H2
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L : ℝ} (hL : ∀ x, ‖fderiv ℝ g x‖ ≤ L) {M : ℝ≥0} (lip : LipschitzWith M (fderiv ℝ g))
    (c : E) {r : ℝ} (r0 : 0 < r)
    (geom : ∀ x ∈ ball c (3*r),
      x ∈ (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ↔ x ∈ flatPositiveSide i)
    (loc : (euclideanGraphChart i g gs.continuous) ⁻¹' Ω ∩ ball c (3*r) ⊆
      (euclideanGraphChart i g gs.continuous) ⁻¹' (Ω \ closedBall (p:E) s)) :
    let C := euclideanGraphChart i g gs.continuous
    let G := C ⁻¹' Ω
    let U := G ∩ ball c (r/2)
    ∃ v : zeroDirichletGraph G,
      (canonicalGreenCandidate oΩ κ p ∘ C) =ᵐ[(ℒ).restrict U] (⇑v.val.1) ∧
      (fun x => chartFiber C x (gradient (canonicalGreenCandidate oΩ κ p) (C x))) =ᵐ[(ℒ).restrict U]
        (⇑v.val.2) ∧
      ∀ a b : Fin (d+1), ∃ w : Lp ℝ 2 ℒ,
        weakDirectionalDerivative ℒ U (e a) (fun x => v.val.2 x b) (⇑w) := by
  let C := euclideanGraphChart i g gs.continuous
  let G := C ⁻¹' Ω
  let D := G ∩ ball c (3*r)
  let U := G ∩ ball c (r/2)
  change ∃ v : zeroDirichletGraph G, _
  have ud : U ⊆ D := inter_subset_inter_right _ (ball_subset_ball (by linarith))
  obtain ⟨v,vs,vg,vw,vt⟩ := canonicalGreen_flattened_tangential_H2 oΩ bΩ R0 sub κ rep hd p s0
    inside i gs hL lip c r0 geom loc
  have Is := (euclideanGraphChart_smooth i gs).2
  obtain ⟨B,_,bi⟩ := euclideanGraphChart_bounded_derivatives i gs hL
  obtain ⟨F,hF⟩ := chartEnergyCoefficient_l2 C Is bi v.val.2
  have weak (t : zeroDirichletGraph U) : inner ℝ F t.val.2 = 0 := by
    let t' : zeroDirichletGraph D := ⟨t.val,zeroDirichletGraph_mono ud t.property⟩
    rw [L2.inner_def]
    exact (integral_congr_ae (hF.mono fun x h => congrArg (fun y => inner ℝ y (t.val.2 x)) h)).trans (vw t')
  have tan (k : Fin d) (j : Fin (d+1)) :
      ∃ w : Lp ℝ 2 ℒ, weakDirectionalDerivative ℒ U (e (i.succAbove k))
      (fun x => v.val.2 x j) (⇑w) := by
    obtain ⟨w,hw⟩ := vt (EuclideanSpace.basisFun (Fin d) ℝ k) (e j)
    rw [rellichVerticalSplit_horizontal i k] at hw
    simp_rw [euclidean_gradient_coordinate_inner] at hw
    exact ⟨w,weakDerivative_restrict_open_test inter_subset_right hw⟩
  have nv (j : Fin (d+1)) : ∃ w : Lp ℝ 2 ℒ,
      weakDirectionalDerivative ℒ U (e i) (fun x => v.val.2 x j) (⇑w) := by
    apply graphWeakH2_normal_component v F weak i (graphSlopeCoord i g) (graphVertCoeff i g)
      (graphSlopeCoord_smooth i gs) (graphVertCoeff_smooth i gs) (fun x => by
        dsimp [graphVertCoeff]; exact le_add_of_nonneg_right (sq_nonneg _))
    · intro x
      rw [← rellichVerticalSplit_vertical i]
      exact graphVertCoeff_vertical_zero i gs x
    · intro j x
      rw [← rellichVerticalSplit_vertical i]
      exact graphSlopeCoord_vertical_zero i gs j x
    · exact graphSlopeCoord_bounded i hL
    · intro j k
      exact graphSlopeCoord_deriv_bounded i gs lip j (e (i.succAbove k))
    · intro j
      filter_upwards [hF] with x hx
      rw [hx,graphChart_coefficient_horiz_coord i gs x (v.val.2 x) j,mul_comm]
      rfl
    · filter_upwards [hF] with x hx
      rw [hx,graphChart_coefficient_vert_coord i gs x (v.val.2 x)]
      rfl
    · exact tan
  refine ⟨v,ae_mono (Measure.restrict_mono_set _ ud) vs,
    ae_mono (Measure.restrict_mono_set _ ud) vg,?_⟩
  intro a b
  by_cases ha : a = i
  · subst a
    exact nv b
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ha
    exact tan k b

#print axioms canonicalGreen_flattened_weak_H2
end
end WassersteinHarmonicMapUniqueness
