import MathProofs.WassersteinInteriorDirectionalKinetic
import MathProofs.WassersteinKineticSegmentClosure
import Mathlib.Analysis.Convex.Basic

/-! Put the interior chord estimate in the actual nonlocal kernel's
coordinates and identify the exact twice-dual-penalty integrand. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1900000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem chordAction_eq_two_dualPenalty (κ : Kernel X Y) (v : Fin (d+1) → P → Y)
    (x z : E) :
    chordAction κ v x z = 2*kernelDualPenalty (euclidSourceKernel κ) (euclidVelocity v) x z := by
  unfold chordAction kernelDualPenalty
  have e : (fun y : Y ↦ ‖dualEuclidean q (phaseDirectionalVelocity z v ((T).symm x,y))‖^2) =
      (fun y : Y ↦ ‖directionSum (euclidVelocity v (x,y)) z‖^2) := by
    funext y
    rw [phaseDirectionalVelocity_euclidean]
    rfl
  rw [e]
  change _ = 2 * ((∫ y, ‖directionSum (euclidVelocity v (x,y)) z‖ ^ 2
    ∂κ ((T).symm x))/2)
  ring

theorem actual_interior_chord_metricDualPair {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity Ω κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p : E×E ∂dualPairMeasure (euclidSourceDomain Ω),
      straightInterior (euclidSourceDomain Ω) p.1 (t • p.2) →
      metricDualPair (euclidSourceDomain Ω) t
        (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤
        t^2*∫ u, (euclidSourceDomain Ω).indicator
          (fun x ↦ 2*kernelDualPenalty (euclidSourceKernel κ) (euclidVelocity v) x p.2)
          (p.1+(u*t) • p.2) ∂directionTime := by
  let S := euclidSourceDomain Ω
  have openS : IsOpen S := euclidSourceDomain_open oΩ
  have H : AdmissibleVelocity ((T) ⁻¹' S) κ v := by
    have eq : ((T) ⁻¹' S) = Ω := by
      ext x
      change (T).symm ((T) x) ∈ Ω ↔ x ∈ Ω
      rw [(T).symm_apply_apply]
    simpa only [eq] using hv
  have A := actual_ae_direction_interior_chord openS bΩ ch H mv hK neK a matchLaw
    ((ℒ).restrict S) ((ℒ).restrict (sourceBall (d+1))) Measure.restrict_le_self ht
  filter_upwards [A] with p hp hseg
  rw [metricDualPair,indicator_of_mem (straightInterior_end hseg)]
  have B := hp hseg
  unfold chordAverage at B
  simp_rw [chordAction_eq_two_dualPenalty] at B
  exact B

theorem straightInterior_of_convex {Ω : Set E} (cΩ : Convex ℝ Ω) {x w : E}
    (hx : x ∈ Ω) (hy : x+w ∈ Ω) : straightInterior Ω x w := by
  intro u hu
  have H := cΩ hx hy (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul] at H
  exact H

theorem actual_convex_chord_metricDualPair {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    (cΩ : Convex ℝ (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity Ω κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p : E×E ∂dualPairMeasure (euclidSourceDomain Ω),
      metricDualPair (euclidSourceDomain Ω) t
        (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤
        t^2*∫ u, (euclidSourceDomain Ω).indicator
          (fun x ↦ 2*kernelDualPenalty (euclidSourceKernel κ) (euclidVelocity v) x p.2)
          (p.1+(u*t) • p.2) ∂directionTime := by
  let S := euclidSourceDomain Ω
  have mS : MeasurableSet S := (euclidSourceDomain_open oΩ).measurableSet
  have p0 : ∀ᵐ p : E×E ∂dualPairMeasure S, p.1 ∈ S :=
    (Measure.quasiMeasurePreserving_fst (μ:=(ℒ).restrict S)
      (ν:=(ℒ).restrict (sourceBall (d+1)))).ae (ae_restrict_mem mS)
  filter_upwards [actual_interior_chord_metricDualPair oΩ bΩ ch hv mv hK neK a matchLaw ht,p0] with p hp hx
  by_cases hy : p.1+t • p.2 ∈ S
  · exact hp (straightInterior_of_convex cΩ hx hy)
  · rw [metricDualPair,indicator_of_notMem hy]
    apply mul_nonneg (sq_nonneg _)
    apply integral_nonneg
    intro u
    apply indicator_nonneg
    intro x _
    rw [← chordAction_eq_two_dualPenalty]
    exact chordAction_nonneg κ v x p.2

theorem actual_convex_nonlocal_limit {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    (cΩ : Convex ℝ (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ]
    [IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω))]
    [IsFiniteMeasure (phaseMeasure Ω κ)]
    {v : Fin (d+1) → P → Y} (hv : AdmissibleVelocity Ω κ v) (mv : ∀ i, Measurable (v i))
    (hmin : kineticAction Ω κ v = dirichletEnergy Ω κ)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    Tendsto (fun t : ℝ ↦ lmtvDirApprox (euclidSourceDomain Ω) t
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) (𝓝[>] 0)
      (𝓝 (dirichletEnergy Ω κ).toReal) := by
  apply euclid_nonlocal_limit_from_minimizing_segments (Nat.succ_pos d)
    oΩ hK neK a κ matchLaw hv mv hmin
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t ht
  exact actual_convex_chord_metricDualPair oΩ bΩ ch cΩ hv mv hK neK a matchLaw ht

#print axioms chordAction_eq_two_dualPenalty
#print axioms actual_interior_chord_metricDualPair
#print axioms actual_convex_chord_metricDualPair
#print axioms actual_convex_nonlocal_limit
end
end WassersteinHarmonicMapUniqueness
