import MathProofs.WassersteinKineticNonlocalClosure
import MathProofs.WassersteinNonlocalUpperFromSegments
import MathProofs.WassersteinDirectionalActionData
import MathProofs.WassersteinMeasurableKineticField

/-! Exact kinetic normalization and limiting comparison from a
one-dimensional Wasserstein segment bound for a minimizing field. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (Coord d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "ℒ" => (volume : Measure X)
local notation "AΩ" => euclidSourceDomain Ω
local notation "U" => Measure.restrict ℒ AΩ

theorem euclid_nonlocal_upper_from_admissible_segments
    (hd : 0 < d) (hΩ : IsOpen Ω) (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → P) (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    {v : Fin d → Phase d q → Y} (hv : AdmissibleVelocity Ω μ v)
    (mv : ∀ i, Measurable (v i)) {t : ℝ} (ht : 0<t)
    (seg : ∀ᵐ p : X×X ∂dualPairMeasure AΩ,
      metricDualPair AΩ t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤
        t^2 * ∫ u, (AΩ).indicator (fun x ↦
          2*kernelDualPenalty (euclidSourceKernel μ) (euclidVelocity v) x p.2)
          (p.1+(u*t) • p.2) ∂directionTime) :
    lmtvDirApprox AΩ t (fun x y ↦ confinedProbabilityDist (a x) (a y)^2) ≤
      (kineticAction Ω μ v).toReal := by
  let κ := euclidSourceKernel μ
  haveI : IsMarkovKernel κ := inferInstanceAs
    (IsMarkovKernel (μ.comap (EuclideanSpace.measurableEquiv (Fin d))
      (EuclideanSpace.measurableEquiv (Fin d)).measurable))
  obtain ⟨iG,eA⟩ := euclidVelocity_action hΩ.measurableSet hv mv
  obtain ⟨iD,mN,iN⟩ := directional_action_integrability (S:=AΩ) κ (euclidVelocity v)
    (euclidVelocity_measurable mv) iG
  let c (x y : X) : ℝ := confinedProbabilityDist (a x) (a y)^2
  let E : ℝ := (∫ p, ∑ i, ‖euclidVelocity v p i‖^2 ∂(U).compProd κ)/2
  have mΩ : MeasurableSet AΩ := (euclidSourceDomain_open hΩ).measurableSet
  have iQ : Integrable (metricDualPair AΩ t (fun x z ↦ c x (x+t • z))) (dualPairMeasure AΩ) :=
    confined_pair_integrable_of_matching_kernel mΩ hK k0 κ a matchLaw t
  have H : lmtvDirApprox AΩ t c ≤ E :=
    lmtv_dir_upper_from_kinetic_segments (Ω:=AΩ) (S:=AΩ) mΩ mΩ hd κ (euclidVelocity v)
      mN iN iD c ht iQ seg
  have nn : 0 ≤ E :=
    div_nonneg (integral_nonneg (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))) (by norm_num)
  change lmtvDirApprox AΩ t c ≤ _
  have eA' : kineticAction Ω μ v = ENNReal.ofReal E := eA
  rw [eA', ENNReal.toReal_ofReal nn]
  exact H

theorem euclid_nonlocal_limit_from_minimizing_segments
    (hd : 0 < d) (hΩ : IsOpen Ω) (hK : IsCompact K) (k0 : K.Nonempty)
    (a : X → P) (μ : Kernel (Coord d) Y)
    [IsMarkovKernel μ] [IsFiniteMeasure U] [IsFiniteMeasure (phaseMeasure Ω μ)]
    (matchLaw : ∀ x ∈ AΩ, euclidSourceKernel μ x = confinedLaw (a x))
    {v : Fin d → Phase d q → Y} (hv : AdmissibleVelocity Ω μ v)
    (mv : ∀ i, Measurable (v i)) (hmin : kineticAction Ω μ v = dirichletEnergy Ω μ)
    (seg : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ p : X×X ∂dualPairMeasure AΩ,
      metricDualPair AΩ t (fun x z ↦ confinedProbabilityDist (a x) (a (x+t • z))^2) p ≤
        t^2 * ∫ u, (AΩ).indicator (fun x ↦
          2*kernelDualPenalty (euclidSourceKernel μ) (euclidVelocity v) x p.2)
          (p.1+(u*t) • p.2) ∂directionTime) :
    Tendsto (fun t : ℝ ↦ lmtvDirApprox AΩ t (fun x y ↦ confinedProbabilityDist (a x) (a y)^2))
      (𝓝[>] 0) (𝓝 ((dirichletEnergy Ω μ).toReal)) := by
  apply euclid_nonlocal_limit_from_asymptotic_upper hd hΩ hK k0 a μ matchLaw tendsto_id
    (s:=fun _ ↦ 0) tendsto_const_nhds
  filter_upwards [seg, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)] with t h ht
  simpa only [add_zero,← hmin] using
    euclid_nonlocal_upper_from_admissible_segments hd hΩ hK k0 a μ matchLaw hv mv ht h

#print axioms euclid_nonlocal_upper_from_admissible_segments
#print axioms euclid_nonlocal_limit_from_minimizing_segments
end
end WassersteinHarmonicMapUniqueness
