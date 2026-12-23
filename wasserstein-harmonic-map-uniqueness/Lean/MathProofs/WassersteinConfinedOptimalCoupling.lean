import MathProofs.WassersteinConfinedMetric
import MathProofs.WassersteinCompactLawSpace

/-! Compactness gives optimal couplings for the *ambient* cost used in the
paper. No gap arises from taking the infimum over ambient couplings rather
than couplings on the compact target. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q

theorem confined_optimal_quadratic_coupling (hK : IsCompact K) (a b : ProbabilityMeasure K) :
    ∃ π : Measure (Y×Y), IsProbabilityMeasure π ∧
      π.map Prod.fst = confinedLaw a ∧ π.map Prod.snd = confinedLaw b ∧
      (∫⁻ z, quadraticCost z ∂π) = wassersteinSquared (confinedLaw a) (confinedLaw b) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace (ProbabilityMeasure (K×K)) := compactSpace_weak_probability
  let A : ProbabilityMeasure (K×K) → ProbabilityMeasure K :=
    fun p ↦ p.map measurable_fst.aemeasurable
  let B : ProbabilityMeasure (K×K) → ProbabilityMeasure K :=
    fun p ↦ p.map measurable_snd.aemeasurable
  let C : Set (ProbabilityMeasure (K×K)) := {p | A p = a ∧ B p = b}
  have cA : Continuous A := ProbabilityMeasure.continuous_map continuous_fst
  have cB : Continuous B := ProbabilityMeasure.continuous_map continuous_snd
  have cC : IsClosed C := (isClosed_eq cA continuous_const).inter (isClosed_eq cB continuous_const)
  let π₀ : ProbabilityMeasure (K×K) := ⟨(a : Measure K).prod (b : Measure K),inferInstance⟩
  have nC : C.Nonempty := ⟨π₀,by
    constructor <;> apply Subtype.ext
    · change Measure.map Prod.fst ((a : Measure K).prod (b : Measure K)) = (a : Measure K)
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    · change Measure.map Prod.snd ((a : Measure K).prod (b : Measure K)) = (b : Measure K)
      rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  let f : K → Y := Subtype.val
  let F : K×K → Y×Y := Prod.map f f
  have em : MeasurableEmbedding f := .subtype_coe hK.measurableSet
  have eF : MeasurableEmbedding F := em.prodMap em
  let cost (z : K×K) := ∑ j : Fin q, (z.1.val j-z.2.val j)^2
  have costM : Continuous cost := by
    unfold cost
    apply continuous_finset_sum
    intro j _
    have h₁ : Continuous (fun z : K×K ↦ z.1.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    have h₂ : Continuous (fun z : K×K ↦ z.2.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    exact (h₁.sub h₂).pow 2
  let φ : BoundedContinuousFunction (K×K) ℝ := BoundedContinuousFunction.mkOfCompact ⟨cost,costM⟩
  have cL : Continuous (fun p : ProbabilityMeasure (K×K) ↦ ∫ z, φ z ∂(p : Measure (K×K))) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
  obtain ⟨m,hm,hmn⟩ := cC.isCompact.exists_isMinOn nC cL.continuousOn
  let π := (m : Measure (K×K)).map F
  have pπ : IsProbabilityMeasure π := (m.map eF.measurable.aemeasurable).property
  have m1 (p : ProbabilityMeasure (K×K)) : ((p : Measure (K×K)).map F).map Prod.fst =
      ((A p : Measure K)).map f := by
    rw [Measure.map_map measurable_fst eF.measurable,ProbabilityMeasure.toMeasure_map,
      Measure.map_map em.measurable measurable_fst]; rfl
  have m2 (p : ProbabilityMeasure (K×K)) : ((p : Measure (K×K)).map F).map Prod.snd =
      ((B p : Measure K)).map f := by
    rw [Measure.map_map measurable_snd eF.measurable,ProbabilityMeasure.toMeasure_map,
      Measure.map_map em.measurable measurable_snd]; rfl
  have fstπ : π.map Prod.fst = confinedLaw a := by rw [show π = _ from rfl,m1,hm.1]; rfl
  have sndπ : π.map Prod.snd = confinedLaw b := by rw [show π = _ from rfl,m2,hm.2]; rfl
  have eqCost (p : ProbabilityMeasure (K×K)) :
      (∫⁻ z, quadraticCost z ∂((p : Measure (K×K)).map F)) =
        ENNReal.ofReal (∫ z, φ z ∂(p : Measure (K×K))) := by
    rw [lintegral_map (quadraticCost_measurable q) eF.measurable]
    exact (ofReal_integral_eq_lintegral_ofReal (φ.integrable (p : Measure (K×K)))
      (ae_of_all _ fun z ↦ by change 0 ≤ cost z; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).symm
  refine ⟨π,pπ,fstπ,sndπ,le_antisymm ?_ ?_⟩
  · unfold wassersteinSquared
    apply le_iInf
    rintro ⟨σ,h₁,h₂⟩
    haveI : IsProbabilityMeasure σ := ⟨by
      have E := Measure.map_apply (μ:=σ) measurable_fst MeasurableSet.univ
      simpa only [h₁,preimage_univ,measure_univ] using E.symm⟩
    have aeK (p : ProbabilityMeasure K) : ∀ᵐ x ∂confinedLaw p, x ∈ K :=
      (em.ae_map_iff).mpr (ae_of_all _ fun x : K ↦ x.property)
    have s₁ : ∀ᵐ z ∂σ, z.1 ∈ K := by
      apply (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).mp
      rw [h₁]
      exact aeK a
    have s₂ : ∀ᵐ z ∂σ, z.2 ∈ K := by
      apply (ae_map_iff measurable_snd.aemeasurable hK.measurableSet).mp
      rw [h₂]
      exact aeK b
    have sF : ∀ᵐ z ∂σ, z ∈ range F := by
      filter_upwards [s₁,s₂] with z z₁ z₂
      exact ⟨(⟨z.1,z₁⟩,⟨z.2,z₂⟩),by cases z; rfl⟩
    let p : ProbabilityMeasure (K×K) := ⟨σ.comap F,eF.isProbabilityMeasure_comap sF⟩
    have mapP : (p : Measure (K×K)).map F = σ := by
      change (σ.comap F).map F = σ
      rw [eF.map_comap,restrict_eq_self_of_ae_mem sF]
    have pC : p ∈ C := by
      constructor <;> apply Subtype.ext
      · have e := (m1 p).symm.trans (congrArg (fun v : Measure (Y×Y) ↦ v.map Prod.fst) mapP)
        change Measure.map f (A p : Measure K) = σ.map Prod.fst at e
        rw [h₁,confinedLaw] at e
        have x := congrArg (fun s : Measure Y ↦ s.comap f) e
        change ((A p : Measure K).map f).comap f = ((a : Measure K).map f).comap f at x
        simpa only [em.comap_map] using x
      · have e := (m2 p).symm.trans (congrArg (fun v : Measure (Y×Y) ↦ v.map Prod.snd) mapP)
        change Measure.map f (B p : Measure K) = σ.map Prod.snd at e
        rw [h₂,confinedLaw] at e
        have x := congrArg (fun s : Measure Y ↦ s.comap f) e
        change ((B p : Measure K).map f).comap f = ((b : Measure K).map f).comap f at x
        simpa only [em.comap_map] using x
    change (∫⁻ z, quadraticCost z ∂((m : Measure (K×K)).map F)) ≤ ∫⁻ z, quadraticCost z ∂σ
    rw [← mapP,eqCost,eqCost]
    exact ENNReal.ofReal_le_ofReal (hmn pC)
  · unfold wassersteinSquared
    let cp : {p : Measure (Y×Y) // p.map Prod.fst = confinedLaw a ∧ p.map Prod.snd = confinedLaw b} :=
      ⟨π,fstπ,sndπ⟩
    exact iInf_le (fun p : {p : Measure (Y×Y) // p.map Prod.fst = confinedLaw a ∧
      p.map Prod.snd = confinedLaw b} ↦ ∫⁻ z, quadraticCost z ∂p.val) cp

#print axioms confined_optimal_quadratic_coupling
end
end WassersteinHarmonicMapUniqueness
