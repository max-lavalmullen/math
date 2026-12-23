import MathProofs.WassersteinKineticMeasurableLower
import MathProofs.WassersteinLawMeasurability
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The variable-time law of the contractive EVI flow is a genuine
Borel Markov kernel, even for initially singular probability laws. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1300000

theorem nonnegative_time_flow_continuous {Z : Type*} [MetricSpace Z]
    {S : ℝ → Z → Z} (cs : ∀ z, Continuous (fun t ↦ S t z))
    (contract : ∀ t ≥ (0:ℝ), ∀ z w, dist (S t z) (S t w) ≤ dist z w) :
    Continuous (fun p : ℝ×Z ↦ S (max p.1 0) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have aux : Continuous (fun v : ℝ×Z ↦ S (max v.1 0) p.2) :=
    (cs p.2).comp (continuous_fst.max continuous_const)
  have h₁ := Metric.continuousAt_iff'.mp (aux.continuousAt (x:=p)) (ε/2) (by positivity)
  have h₂ := Metric.continuousAt_iff'.mp (continuous_snd.continuousAt (x:=p)) (ε/2) (by positivity)
  filter_upwards [h₁,h₂] with v hv hz
  exact (dist_triangle _ (S (max v.1 0) p.2) _).trans_lt
    (by have C := contract (max v.1 0) (le_max_right _ _) v.2 p.2; linarith)

variable {d q : ℕ} {K : Set (Coord q)}
local notation "E" => SourceEuclidean d
local notation "X" => Coord d
local notation "Y" => Coord q
local notation "P" => ProbabilityMeasure K
local notation "π" => EuclideanSpace.measurableEquiv (Fin d)

theorem measurable_confinedLaw : Measurable (confinedLaw (K:=K)) :=
  (Measure.measurable_map Subtype.val measurable_subtype_coe).comp measurable_subtype_coe

def confinedMapKernel (a : E → P) (ma : Measurable a) : Kernel X Y :=
  ⟨fun x ↦ confinedLaw (a ((π).symm x)),
    measurable_confinedLaw.comp (ma.comp (π).symm.measurable)⟩

instance (a : E → P) (ma : Measurable a) : IsMarkovKernel (confinedMapKernel a ma) :=
  ⟨fun x ↦ confinedLaw_isProbability (a ((π).symm x))⟩

theorem euclid_confinedMapKernel (a : E → P) (ma : Measurable a) (x : E) :
    euclidSourceKernel (confinedMapKernel a ma) x = confinedLaw (a x) := by
  change confinedLaw (a ((π).symm ((π) x))) = _
  rw [(π).symm_apply_apply]

theorem borel_confined_law_on_source {Ω : Set X} (oΩ : IsOpen Ω) (hK : IsCompact K)
    (a₀ : P) (a : E → P) (κ : Kernel X Y)
    (law : ∀ x ∈ euclidSourceDomain Ω, euclidSourceKernel κ x = confinedLaw (a x)) :
    ∃ b : E → P, Measurable b ∧ ∀ x ∈ euclidSourceDomain Ω, b x = a x := by
  classical
  let D := euclidSourceDomain Ω
  let b := D.piecewise a (fun _ ↦ a₀)
  refine ⟨b,?_,fun x hx ↦ piecewise_eq_of_mem D a _ hx⟩
  change Measurable (fun x ↦ if x ∈ D then a x else a₀)
  exact Measurable.dite (restricted_confined_law_measurable hK (euclidSourceKernel κ) a law)
    measurable_const (euclidSourceDomain_open oΩ).measurableSet

theorem compact_probability_borel (hK : IsCompact K) (neK : K.Nonempty) :
    BorelSpace P := by
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  let m : MeasurableSpace P := inferInstance
  refine ⟨le_antisymm ?_ OpensMeasurableSpace.borel_le⟩
  change m ≤ borel P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  have eqK : (inferInstance : MeasurableSpace K) =
      MeasurableSpace.generateFrom {s : Set K | IsClosed s} :=
    (BorelSpace.measurable_eq (α:=K)).trans borel_eq_generateFrom_isClosed
  have hc : Measurable (fun p : P ↦ (p : Measure K)) := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure eqK isPiSystem_isClosed
    intro s hs
    have us : UpperSemicontinuous (fun p : P ↦ (p : Measure K) s) := by
      apply upperSemicontinuous_iff_limsup_le.mpr
      intro p
      exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hs
    exact us.measurable
  have mi : @Measurable P P (borel P) m id := hc.subtype_mk
  exact fun s hs ↦ mi hs

theorem variable_time_confined_law_measurable (hK : IsCompact K) (neK : K.Nonempty)
    {S : ℝ → P → P} (cs : ∀ z, Continuous (fun t ↦ S t z))
    (contract : ∀ t ≥ (0:ℝ), ∀ z w, confinedProbabilityDist (S t z) (S t w) ≤ confinedProbabilityDist z w)
    {a : E → P} (ma : Measurable a) {h : E → ℝ} (mh : Measurable h) :
    Measurable (fun x ↦ S (max (h x) 0) (a x)) := by
  letI : MetricSpace P := confinedWassersteinMetric hK neK
  letI : OpensMeasurableSpace P := compact_probability_opensMeasurable hK neK
  letI : BorelSpace P := compact_probability_borel hK neK
  have C := nonnegative_time_flow_continuous cs contract
  exact C.measurable.comp (mh.prodMk ma)

#print axioms nonnegative_time_flow_continuous
#print axioms measurable_confinedLaw
#print axioms euclid_confinedMapKernel
#print axioms borel_confined_law_on_source
#print axioms compact_probability_borel
#print axioms variable_time_confined_law_measurable
end
end WassersteinHarmonicMapUniqueness
