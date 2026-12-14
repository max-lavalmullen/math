import MathProofs.WassersteinNormalizedChartDQBound
import MathProofs.WassersteinTangentialWeakRecovery
import MathProofs.WassersteinFlatDQSupport
import MathProofs.WassersteinRellichNestedCapCutoffs

/-! Canonical Green in a genuine smooth epigraph patch has tangential
weak L² derivatives of its flattened Sobolev gradient. This is not yet
full H², classical boundary regularity, or the reverse Hölder estimate. -/
open Set Filter Metric MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 2200000 in
theorem canonicalGreen_flattened_tangential_H2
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
    let D := G ∩ ball c (3*r)
    ∃ v : zeroDirichletGraph G,
      (canonicalGreenCandidate oΩ κ p ∘ C) =ᵐ[(ℒ).restrict D] (⇑v.val.1) ∧
      (fun x => chartFiber C x (gradient (canonicalGreenCandidate oΩ κ p) (C x))) =ᵐ[(ℒ).restrict D]
        (⇑v.val.2) ∧
      (∀ t : zeroDirichletGraph D,
        ∫ x, inner ℝ (chartEnergyCoefficient C x (v.val.2 x)) (t.val.2 x) ∂ℒ = 0) ∧
      ∀ (τ : X) (e : E), ∃ w : Lp ℝ 2 ℒ,
        weakDirectionalDerivative ℒ (ball c (r/2)) (rellichVerticalSplit i (τ,0))
          (fun x => inner ℝ (v.val.2 x) e) (⇑w) := by
  let C := euclideanGraphChart i g gs.continuous
  let G := C ⁻¹' Ω
  let D := G ∩ ball c (3*r)
  let S := flatPositiveSide i ∩ ball c (2*r)
  change ∃ v : zeroDirichletGraph G, _
  have hD : MeasurableSet D := (oΩ.measurableSet.preimage C.continuous.measurable).inter measurableSet_ball
  obtain ⟨v,vs,vg,vw⟩ := canonicalGreen_flattened_all_tests oΩ bΩ R0 sub κ rep hd p s0 inside
    i gs hL hD loc
  obtain ⟨B,bf,bi⟩ := euclideanGraphChart_bounded_derivatives i gs hL
  obtain ⟨cs,is⟩ := euclideanGraphChart_smooth i gs
  let B' := max 1 (B+1)
  have bp : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bB : B ≤ B' := (show B ≤ B+1 by linarith).trans (le_max_right _ _)
  have b1 (x : E) : ‖fderiv ℝ C x‖ ≤ B' := (bf x).trans bB
  have b2 (x : E) : ‖fderiv ℝ C.symm x‖ ≤ B' := (bi x).trans bB
  obtain ⟨F,hF⟩ := chartEnergyCoefficient_l2 C is b2 v.val.2
  have weak (t : zeroDirichletGraph D) : inner ℝ F t.val.2 = 0 := by
    rw [L2.inner_def]
    exact (integral_congr_ae (hF.mono fun x h => congrArg (fun y => inner ℝ y (t.val.2 x)) h)).trans (vw t)
  obtain ⟨_,_,cut⟩ := rellich_nested_cap_cutoffs (d := d+1)
  obtain ⟨η,ψ,ηs,_,ηc,_,ηB,η1,ηsub,_,_,_⟩ := cut c (show 0 < r/2 by positivity)
  have ηg := gradient_contDiff_supported ηs ηc
  obtain ⟨N,Ng⟩ := ηg.2.exists_bound_of_continuous ηg.1
  have N0 : 0 ≤ N := (norm_nonneg _).trans (Ng 0)
  have Bη (x : E) : ‖η x‖ ≤ 1 := by simpa [Real.norm_of_nonneg (ηB x).1] using (ηB x).2
  have η2sub : tsupport (η^2) ⊆ closedBall c r := by
    rw [pow_two]
    exact tsupport_mul_subset_left.trans (ηsub.trans (by simpa only [show 2*(r/2) = r by ring] using
      (ball_subset_closedBall : ball c r ⊆ closedBall c r)))
  refine ⟨v,vs,vg,vw,?_⟩
  intro τ e
  let z := rellichVerticalSplit i (τ,0)
  let ell : ℝ := 1/B'^2
  let P : ℝ := B'^2
  let K : ℝ := ((2*B')*(M * ‖graphHorizontal i‖^2 * ‖graphVertical i‖)) * ‖z‖
  let H : ℝ := (4*P^2/ell+1)*(N^2*(‖z‖ * ‖v.val.2‖)^2) +
       (K^2/ell+K^2)*(1^2*‖v.val.2‖^2)
  have ell0 : 0 < ell := by dsimp [ell]; positivity
  have P0 : 0 ≤ P := sq_nonneg _
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have H0 : 0 ≤ H := by dsimp [H]; positivity
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ‖t•z‖ < r := by
    have hc : Continuous (fun t : ℝ => ‖t • z‖) := (continuous_id.smul continuous_const).norm
    have ev : ∀ᶠ t : ℝ in 𝓝 0, ‖t•z‖ < r :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using r0)
    have ep : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact ep.and (ev.filter_mono nhdsWithin_le_nhds)
  have Ht : ∀ᶠ t : ℝ in 𝓝[>] 0, (∫ x, (η x)^2*‖graphDQGrad v (t•z) t⁻¹ x‖^2 ∂ℒ) ≤ H/(ell/2) := by
    filter_upwards [ht] with t ht
    have shift : rellichVerticalSplit i (t•τ,0) = t•z := by
      rw [← (rellichVerticalSplit i).map_smul]
      congr 1
      simp
    obtain ⟨h0,h1,h2,h3⟩ := nested_flat_DQ_support i (t•τ) c r0
      (by rw [shift]; exact ht.2) geom η2sub
    rw [shift] at h1 h3
    have W := uniform_dirichlet_DQ_energy v F (chartEnergyCoefficient C) hF weak z ht.1.ne'
      ηs zero_le_one N0 Bη Ng h0 h1 h2 h3 ell0 P0 K0
      (fun x w => by
        simpa only [ell,one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using
          chartEnergyCoefficient_coercive C cs is bp b1 x w)
      (chartEnergyCoefficient_bound C b2)
      (fun x => chartCoefficient_normalized_DQ i gs lip bp.le b2 x z ht.1.ne')
    exact (le_div_iff₀ (by positivity : 0 < ell/2)).mpr (by rw [mul_comm]; exact W)
  obtain ⟨q,_,hq⟩ := tangential_gradient_component_weak_of_energy v measurableSet_ball z e
    ηs.continuous.aestronglyMeasurable (fun x hx => η1 x (ball_subset_closedBall hx))
    zero_le_one Bη (by positivity : 0 ≤ H/(ell/2)) Ht
  exact ⟨q,hq⟩

#print axioms canonicalGreen_flattened_tangential_H2
end
end WassersteinHarmonicMapUniqueness
