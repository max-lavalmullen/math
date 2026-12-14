import MathProofs.WassersteinConfinedOptimalCoupling
import MathProofs.WassersteinConfinedMovement

/-! Compact common-base triples retain both exact optimal base couplings.
This is the geometric input for generalized geodesics, independent of
any entropy or differentiability assumption. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q

abbrev ConfinedTriple (K : Set Y) := (K × K) × K

def tripleLeft (z : ConfinedTriple K) : K := z.1.1
def tripleBase (z : ConfinedTriple K) : K := z.1.2
def tripleRight (z : ConfinedTriple K) : K := z.2

theorem tripleLeft_continuous : Continuous (tripleLeft (K:=K)) :=
  continuous_fst.comp continuous_fst
theorem tripleBase_continuous : Continuous (tripleBase (K:=K)) :=
  continuous_snd.comp continuous_fst
theorem tripleRight_continuous : Continuous (tripleRight (K:=K)) :=
  continuous_snd

def coordQuad (x y : Y) : ℝ := ∑ j : Fin q, (x j-y j)^2

theorem coordQuad_nonneg (x y : Y) : 0 ≤ coordQuad x y :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg _

theorem coordQuad_comm (x y : Y) : coordQuad x y = coordQuad y x := by
  unfold coordQuad
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coordQuad_cont (f g : ConfinedTriple K → K) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ coordQuad (f z).val (g z).val) := by
  unfold coordQuad
  apply continuous_finset_sum
  intro j _
  have e₁ := (continuous_apply j).comp (continuous_subtype_val.comp hf)
  have e₂ := (continuous_apply j).comp (continuous_subtype_val.comp hg)
  exact (e₁.sub e₂).pow 2

def tripleQuad (p : ProbabilityMeasure (ConfinedTriple K)) (f g : ConfinedTriple K → K) : ℝ :=
  ∫ z, coordQuad (f z).val (g z).val ∂(p : Measure (ConfinedTriple K))

def tripleMarginal (p : ProbabilityMeasure (ConfinedTriple K)) (f : ConfinedTriple K → K)
    (hf : Continuous f) : ProbabilityMeasure K := p.map hf.measurable.aemeasurable

theorem tripleMarginal_cont (f : ConfinedTriple K → K) (hf : Continuous f) :
    Continuous (fun p ↦ tripleMarginal p f hf) := ProbabilityMeasure.continuous_map hf

theorem tripleQuad_integrable (hK : IsCompact K) (p : ProbabilityMeasure (ConfinedTriple K))
    {f g : ConfinedTriple K → K} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun z ↦ coordQuad (f z).val (g z).val) (p : Measure (ConfinedTriple K)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (BoundedContinuousFunction.mkOfCompact ⟨_,coordQuad_cont f g hf hg⟩).integrable _

theorem tripleQuad_nonneg (p : ProbabilityMeasure (ConfinedTriple K)) (f g : ConfinedTriple K → K) :
    0 ≤ tripleQuad p f g := integral_nonneg (fun _ ↦ coordQuad_nonneg _ _)

theorem tripleQuad_cont (hK : IsCompact K) (f g : ConfinedTriple K → K)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun p ↦ tripleQuad p f g) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨_,coordQuad_cont f g hf hg⟩)

theorem tripleMarginal_dist_sq_le (hK : IsCompact K)
    (p : ProbabilityMeasure (ConfinedTriple K)) {f g : ConfinedTriple K → K}
    (hf : Continuous f) (hg : Continuous g) :
    confinedProbabilityDist (tripleMarginal p f hf) (tripleMarginal p g hg)^2 ≤ tripleQuad p f g := by
  let P (z : ConfinedTriple K) : Y×Y := ((f z).val,(g z).val)
  let π := (p : Measure (ConfinedTriple K)).map P
  have mP : Measurable P :=
    (measurable_subtype_coe.comp hf.measurable).prodMk (measurable_subtype_coe.comp hg.measurable)
  have pl : π.map Prod.fst = confinedLaw (tripleMarginal p f hf) := by
    rw [show π = _ from rfl,Measure.map_map measurable_fst mP,confinedLaw,tripleMarginal,
      ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_subtype_coe hf.measurable]
    rfl
  have pr : π.map Prod.snd = confinedLaw (tripleMarginal p g hg) := by
    rw [show π = _ from rfl,Measure.map_map measurable_snd mP,confinedLaw,tripleMarginal,
      ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_subtype_coe hg.measurable]
    rfl
  have upper : wassersteinSquared (confinedLaw (tripleMarginal p f hf))
      (confinedLaw (tripleMarginal p g hg)) ≤ ∫⁻ z, quadraticCost z ∂π := by
    unfold wassersteinSquared
    let j : {ρ : Measure (Y×Y) // ρ.map Prod.fst = confinedLaw (tripleMarginal p f hf) ∧
      ρ.map Prod.snd = confinedLaw (tripleMarginal p g hg)} := ⟨π,pl,pr⟩
    exact iInf_le _ j
  have cost : (∫⁻ z, quadraticCost z ∂π) = ENNReal.ofReal (tripleQuad p f g) := by
    rw [show π = _ from rfl,lintegral_map (quadraticCost_measurable q) mP]
    exact (ofReal_integral_eq_lintegral_ofReal (tripleQuad_integrable hK p hf hg)
      (ae_of_all _ fun z ↦ coordQuad_nonneg (f z).val (g z).val)).symm
  rw [confined_wassersteinSquared_eq_ofReal hK, cost] at upper
  exact (ENNReal.ofReal_le_ofReal_iff (tripleQuad_nonneg p f g)).mp upper

def OptimalCommonBaseTriple (p : ProbabilityMeasure (ConfinedTriple K))
    (a x y : ProbabilityMeasure K) : Prop :=
  tripleMarginal p tripleBase tripleBase_continuous = a ∧
  tripleMarginal p tripleLeft tripleLeft_continuous = x ∧
  tripleMarginal p tripleRight tripleRight_continuous = y ∧
  tripleQuad p tripleLeft tripleBase = confinedProbabilityDist x a ^ 2 ∧
  tripleQuad p tripleBase tripleRight = confinedProbabilityDist a y ^ 2

theorem exists_optimal_common_base_triple (hK : IsCompact K) (a x y : ProbabilityMeasure K) :
    ∃ p : ProbabilityMeasure (ConfinedTriple K), OptimalCommonBaseTriple p a x y := by
  obtain ⟨π,pπ,pa,pb,cπ⟩ := confined_optimal_quadratic_coupling hK x a
  obtain ⟨σ,pσ,sa,sb,cσ⟩ := confined_optimal_quadratic_coupling hK a y
  letI := pπ
  letI := pσ
  obtain ⟨τ,tπ,tσ⟩ := glue_couplings π σ (pb.trans sa.symm)
  haveI : IsProbabilityMeasure τ := ⟨by
    have E := Measure.map_apply (μ:=τ) measurable_fst MeasurableSet.univ
    simpa only [tπ,preimage_univ,measure_univ] using E.symm⟩
  let F (z : ConfinedTriple K) : (Y×Y)×Y := ((z.1.1.val,z.1.2.val),z.2.val)
  have em : MeasurableEmbedding (Subtype.val : K → Y) := .subtype_coe hK.measurableSet
  have eF : MeasurableEmbedding F := (em.prodMap em).prodMap em
  let l (z : (Y×Y)×Y) := z.1.1
  let m (z : (Y×Y)×Y) := z.1.2
  let r (z : (Y×Y)×Y) := z.2
  have ml : Measurable l := measurable_fst.comp measurable_fst
  have mm : Measurable m := measurable_snd.comp measurable_fst
  have mr : Measurable r := measurable_snd
  have ls : τ.map l = confinedLaw x := by
    change τ.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,tπ,pa]
  have ms : τ.map m = confinedLaw a := by
    change τ.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst,tπ,pb]
  have rs : τ.map r = confinedLaw y := by
    change τ.map (Prod.snd ∘ (fun z : (Y×Y)×Y ↦ (z.1.2,z.2))) = _
    rw [← Measure.map_map measurable_snd (mm.prodMk mr),tσ,sb]
  have aeK (u : ProbabilityMeasure K) : ∀ᵐ z ∂confinedLaw u, z ∈ K :=
    em.ae_map_iff.mpr (ae_of_all _ fun z : K ↦ z.property)
  have support (f : (Y×Y)×Y → Y) (hm : Measurable f) (u : ProbabilityMeasure K)
      (hu : τ.map f = confinedLaw u) : ∀ᵐ z ∂τ, f z ∈ K := by
    apply (ae_map_iff hm.aemeasurable hK.measurableSet).mp
    rw [hu]
    exact aeK u
  have sF : ∀ᵐ z ∂τ, z ∈ range F := by
    filter_upwards [support l ml x ls,support m mm a ms,support r mr y rs] with z hl hm hr
    exact ⟨((⟨z.1.1,hl⟩,⟨z.1.2,hm⟩),⟨z.2,hr⟩),by rcases z with ⟨⟨_,_⟩,_⟩; rfl⟩
  let p : ProbabilityMeasure (ConfinedTriple K) := ⟨τ.comap F,eF.isProbabilityMeasure_comap sF⟩
  have mapP : (p : Measure (ConfinedTriple K)).map F = τ := by
    change (τ.comap F).map F = τ
    rw [eF.map_comap,restrict_eq_self_of_ae_mem sF]
  have marg (f : ConfinedTriple K → K) (hf : Continuous f)
      (g : (Y×Y)×Y → Y) (hg : Measurable g) (u : ProbabilityMeasure K)
      (eq : Subtype.val ∘ f = g ∘ F) (he : τ.map g = confinedLaw u) :
      tripleMarginal p f hf = u := by
    apply Subtype.ext
    have s : ((tripleMarginal p f hf : ProbabilityMeasure K) : Measure K).map Subtype.val =
        (u : Measure K).map Subtype.val := by
      rw [tripleMarginal,ProbabilityMeasure.toMeasure_map,Measure.map_map em.measurable hf.measurable,
        eq,← Measure.map_map hg eF.measurable,mapP,he,confinedLaw]
    have e := congrArg (fun m : Measure Y ↦ m.comap (Subtype.val : K → Y)) s
    simpa only [em.comap_map] using e
  refine ⟨p,marg _ tripleBase_continuous m mm a rfl ms,
    marg _ tripleLeft_continuous l ml x rfl ls,marg _ tripleRight_continuous r mr y rfl rs,?_,?_⟩
  · have I : ENNReal.ofReal (tripleQuad p tripleLeft tripleBase) = ∫⁻ z,quadraticCost z ∂π := by
      rw [← tπ,lintegral_map (quadraticCost_measurable q) measurable_fst,← mapP,
        lintegral_map (show Measurable (fun z : (Y×Y)×Y ↦ quadraticCost z.1) from
          (quadraticCost_measurable q).comp measurable_fst) eF.measurable]
      exact ofReal_integral_eq_lintegral_ofReal (tripleQuad_integrable hK p tripleLeft_continuous tripleBase_continuous)
        (ae_of_all _ fun z ↦ coordQuad_nonneg z.1.1.val z.1.2.val)
    rw [cπ,confined_wassersteinSquared_eq_ofReal hK] at I
    exact (ENNReal.ofReal_eq_ofReal_iff (tripleQuad_nonneg _ _ _) (sq_nonneg _)).mp I
  · have I : ENNReal.ofReal (tripleQuad p tripleBase tripleRight) = ∫⁻ z,quadraticCost z ∂σ := by
      rw [← tσ,lintegral_map (quadraticCost_measurable q) (mm.prodMk mr),← mapP,
        lintegral_map (show Measurable (fun z : (Y×Y)×Y ↦ quadraticCost (z.1.2,z.2)) from
          (quadraticCost_measurable q).comp (mm.prodMk mr)) eF.measurable]
      exact ofReal_integral_eq_lintegral_ofReal (tripleQuad_integrable hK p tripleBase_continuous tripleRight_continuous)
        (ae_of_all _ fun z ↦ coordQuad_nonneg z.1.2.val z.2.val)
    rw [cσ,confined_wassersteinSquared_eq_ofReal hK] at I
    exact (ENNReal.ofReal_eq_ofReal_iff (tripleQuad_nonneg _ _ _) (sq_nonneg _)).mp I

#print axioms tripleQuad_integrable
#print axioms tripleQuad_cont
#print axioms tripleMarginal_cont
#print axioms tripleMarginal_dist_sq_le
#print axioms exists_optimal_common_base_triple
end
end WassersteinHarmonicMapUniqueness
