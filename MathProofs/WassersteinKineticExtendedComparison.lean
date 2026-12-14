import MathProofs.WassersteinNonconvexKineticLimit
import MathProofs.WassersteinInfiniteKineticLimit

/-! The real-valued nonlocal energies converge to the exact kinetic
action in the extended sense; comparison survives passage to the limit. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure E)

theorem actual_extended_kinetic_nonlocal_limit {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ : Kernel X Y} [IsMarkovKernel κ]
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a : E → ProbabilityMeasure K)
    (matchLaw : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal (lmtvDirApprox (euclidSourceDomain Ω) t
      (fun x y ↦ confinedProbabilityDist (a x) (a y)^2))) (𝓝[>] 0)
      (𝓝 (dirichletEnergy Ω κ)) := by
  by_cases H : dirichletEnergy Ω κ = ⊤
  · rw [H]
    obtain ⟨finS,finΩ⟩ := bounded_euclid_and_phase_source_volume oΩ bΩ
    haveI : IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    haveI : IsFiniteMeasure ((volume : Measure X).restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    haveI : IsFiniteMeasure (phaseMeasure Ω κ) := ⟨by
      rw [phaseMeasure,Measure.compProd_apply_univ]
      exact measure_lt_top _ _⟩
    exact ENNReal.tendsto_ofReal_atTop.comp
      (euclid_nonlocal_tendsto_top_of_infinite_kinetic (Nat.succ_pos d) oΩ hK neK a κ matchLaw H)
  · have A := actual_finite_kinetic_nonlocal_limit oΩ bΩ ch (lt_top_iff_ne_top.mpr H) hK neK a matchLaw
    simpa only [Function.comp_def, ENNReal.ofReal_toReal H] using
      (ENNReal.continuous_ofReal.tendsto ((dirichletEnergy Ω κ).toReal)).comp A

theorem actual_kinetic_comparison_from_nonlocal_cross_term {Ω : Set X} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded (euclidSourceDomain Ω))
    (ch : HasRigidLipschitzBoundaryCharts (euclidSourceDomain Ω))
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (finK : dirichletEnergy Ω κ < ⊤)
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (a b : E → ProbabilityMeasure K)
    (ka : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x))
    (kb : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel η x = confinedLaw (b x))
    {g : ℝ → ℝ} {c : ℝ} (gc : Tendsto g (𝓝[>] 0) (𝓝 c))
    (cmp : ∀ᶠ t : ℝ in 𝓝[>] 0,
      lmtvDirApprox (euclidSourceDomain Ω) t (fun x y ↦ confinedProbabilityDist (b x) (b y)^2)+g t ≤
      lmtvDirApprox (euclidSourceDomain Ω) t (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)) :
    dirichletEnergy Ω η < ⊤ ∧
      (dirichletEnergy Ω η).toReal+c ≤ (dirichletEnergy Ω κ).toReal := by
  let A (t : ℝ) := lmtvDirApprox (euclidSourceDomain Ω) t (fun x y ↦ confinedProbabilityDist (a x) (a y)^2)
  let B (t : ℝ) := lmtvDirApprox (euclidSourceDomain Ω) t (fun x y ↦ confinedProbabilityDist (b x) (b y)^2)
  have limA : Tendsto A (𝓝[>] 0) (𝓝 (dirichletEnergy Ω κ).toReal) :=
    actual_finite_kinetic_nonlocal_limit oΩ bΩ ch finK hK neK a ka
  have up : (𝓝[>] (0:ℝ)).IsBoundedUnder (· ≤ ·) B := by
    obtain ⟨u,hu⟩ := (limA.sub gc).isBoundedUnder_le.eventually_le
    refine ⟨u,?_⟩
    change ∀ᶠ t in 𝓝[>] 0, B t ≤ u
    filter_upwards [cmp,hu] with t ht h
    exact (le_sub_iff_add_le.mpr ht).trans h
  obtain ⟨finS,finΩ⟩ := bounded_euclid_and_phase_source_volume oΩ bΩ
  haveI : IsFiniteMeasure ((ℒ).restrict (euclidSourceDomain Ω)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI : IsFiniteMeasure ((volume : Measure X).restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  haveI : IsFiniteMeasure (phaseMeasure Ω η) := ⟨by
    rw [phaseMeasure,Measure.compProd_apply_univ]
    exact measure_lt_top _ _⟩
  have finB := dirichletEnergy_finite_iff.mpr
    (finite_kinetic_of_bounded_nonlocal (Nat.succ_pos d) oΩ hK neK b η kb tendsto_id up)
  have limB : Tendsto B (𝓝[>] 0) (𝓝 (dirichletEnergy Ω η).toReal) :=
    actual_finite_kinetic_nonlocal_limit oΩ bΩ ch finB hK neK b kb
  exact ⟨finB,le_of_tendsto_of_tendsto (limB.add gc) limA cmp⟩

#print axioms actual_extended_kinetic_nonlocal_limit
#print axioms actual_kinetic_comparison_from_nonlocal_cross_term
end
end WassersteinHarmonicMapUniqueness
