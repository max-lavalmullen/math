import MathProofs.WassersteinCoordJacobians

/-! The chart optimization is for the same pair costs and the same
common-base triple as the entropy construction. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒY" => (volume : Measure Y)
local notation "ℒH" => (volume : Measure H)

abbrev tripleAmbient (f : ConfinedTriple K → K) : ConfinedTriple K → Y := Subtype.val ∘ f

theorem tripleAmbient_map (p : ProbabilityMeasure (ConfinedTriple K)) {f : ConfinedTriple K → K}
    (hf : Continuous f) :
    (p : Measure (ConfinedTriple K)).map (tripleAmbient f) = confinedLaw (tripleMarginal p f hf) := by
  rw [confinedLaw,tripleMarginal,ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_subtype_coe hf.measurable]

theorem confined_quad_ambient_pair (hK : IsCompact K) (p : ProbabilityMeasure (ConfinedTriple K))
    {f g : ConfinedTriple K → K} (hf : Continuous f) (hg : Continuous g)
    (op : tripleQuad p f g =
      confinedProbabilityDist (tripleMarginal p f hf) (tripleMarginal p g hg)^2) :
    let π := (p : Measure (ConfinedTriple K)).map (fun z ↦ (tripleAmbient f z,tripleAmbient g z))
    (∫⁻ z, quadraticCost z ∂π) = wassersteinSquared (confinedLaw (tripleMarginal p f hf))
      (confinedLaw (tripleMarginal p g hg)) := by
  let F (z : ConfinedTriple K) := (tripleAmbient f z,tripleAmbient g z)
  have eF : Measurable F :=
    (measurable_subtype_coe.comp hf.measurable).prodMk (measurable_subtype_coe.comp hg.measurable)
  change (∫⁻ z, quadraticCost z ∂(p : Measure (ConfinedTriple K)).map F) = _
  rw [lintegral_map (quadraticCost_measurable q) eF,confined_wassersteinSquared_eq_ofReal hK,← op]
  exact (ofReal_integral_eq_lintegral_ofReal (tripleQuad_integrable hK p hf hg)
    (ae_of_all _ fun z ↦ coordQuad_nonneg (f z).val (g z).val)).symm

theorem confined_pair_hilbert_lift {π : Measure (Y × Y)} [IsProbabilityMeasure π]
    (op : (∫⁻ z, quadraticCost z ∂π) =
      wassersteinSquared (π.map Prod.fst) (π.map Prod.snd)) :
    let F := Prod.map (coordHilbert q) (coordHilbert q)
    let πH := π.map F
    AmbientOptimalSquared πH ∧
      πH.map Prod.fst = (π.map Prod.fst).map (coordHilbert q) ∧
      πH.map Prod.snd = (π.map Prod.snd).map (coordHilbert q) := by
  let e := coordHilbert q
  let F := Prod.map e e
  let G := Prod.map e.symm e.symm
  have mF : Measurable F := e.measurable.prodMap e.measurable
  have mG : Measurable G := e.symm.measurable.prodMap e.symm.measurable
  have mf : (π.map F).map Prod.fst = (π.map Prod.fst).map e := by
    rw [Measure.map_map measurable_fst mF,Measure.map_map e.measurable measurable_fst]; rfl
  have mg : (π.map F).map Prod.snd = (π.map Prod.snd).map e := by
    rw [Measure.map_map measurable_snd mF,Measure.map_map e.measurable measurable_snd]; rfl
  refine ⟨?_,mf,mg⟩
  intro σ h₁ h₂
  have fσ : (σ.map G).map Prod.fst = π.map Prod.fst := by
    rw [Measure.map_map measurable_fst mG,
      show Prod.fst ∘ G = e.symm ∘ Prod.fst from rfl, ← Measure.map_map e.symm.measurable measurable_fst,
      h₁,mf,Measure.map_map e.symm.measurable e.measurable]
    simp only [MeasurableEquiv.symm_comp_self,Measure.map_id]
  have sσ : (σ.map G).map Prod.snd = π.map Prod.snd := by
    rw [Measure.map_map measurable_snd mG,
      show Prod.snd ∘ G = e.symm ∘ Prod.snd from rfl, ← Measure.map_map e.symm.measurable measurable_snd,
      h₂,mg,Measure.map_map e.symm.measurable e.measurable]
    simp only [MeasurableEquiv.symm_comp_self,Measure.map_id]
  have B : (∫⁻ z, quadraticCost z ∂π) ≤ ∫⁻ z, quadraticCost z ∂σ.map G := by
    rw [op,wassersteinSquared]
    let κ : {r : Measure (Y × Y) // r.map Prod.fst = π.map Prod.fst ∧
      r.map Prod.snd = π.map Prod.snd} := ⟨σ.map G,fσ,sσ⟩
    exact iInf_le _ κ
  have c : Measurable (fun z : H × H ↦ ENNReal.ofReal (‖z.1-z.2‖^2)) := by fun_prop
  rw [lintegral_map c mF]
  rw [lintegral_map (quadraticCost_measurable q) mG] at B
  calc
    _ = ∫⁻ z, quadraticCost z ∂π := lintegral_congr coordHilbert_cost
    _ ≤ ∫⁻ z, quadraticCost (G z) ∂σ := B
    _ = _ := by
      apply lintegral_congr
      intro z
      rw [← coordHilbert_cost (G z)]
      change ENNReal.ofReal (‖e (e.symm z.1)-e (e.symm z.2)‖^2) = _
      rw [e.apply_symm_apply,e.apply_symm_apply]

theorem confined_graphLaw_coordinates {μ ν : Measure Y} {U : H → H} (mU : Measurable U)
    (push : (μ.map (coordHilbert q)).map U = ν.map (coordHilbert q)) :
    μ.map (fun z ↦ (coordHilbert q).symm (U (coordHilbert q z))) = ν := by
  let e := coordHilbert q
  have HH := congrArg (fun m : Measure H ↦ m.map e.symm) push
  dsimp only at HH
  rw [Measure.map_map e.symm.measurable mU,Measure.map_map e.symm.measurable e.measurable,
    MeasurableEquiv.symm_comp_self,Measure.map_id,Measure.map_map (e.symm.measurable.comp mU) e.measurable] at HH
  exact HH

theorem confined_graphPair_coordinates {π : Measure (Y × Y)} {μ : Measure Y} {U : H → H}
    (mU : Measurable U)
    (push : (μ.map (coordHilbert q)).map (fun z ↦ (z,U z)) =
      π.map (Prod.map (coordHilbert q) (coordHilbert q))) :
    μ.map (fun z ↦ (z,(coordHilbert q).symm (U (coordHilbert q z)))) = π := by
  let e := coordHilbert q
  let G := Prod.map e.symm e.symm
  have mG : Measurable G := e.symm.measurable.prodMap e.symm.measurable
  have F : Measurable (fun z : H ↦ (z,U z)) := measurable_id.prodMk mU
  have Q := congrArg (fun m : Measure (H × H) ↦ m.map G) push
  dsimp only at Q
  rw [Measure.map_map mG F,Measure.map_map (mG.comp F) e.measurable,
    Measure.map_map mG (e.measurable.prodMap e.measurable)] at Q
  have T : G ∘ Prod.map e e = id := by
    funext z
    exact Prod.ext (e.symm_apply_apply z.1) (e.symm_apply_apply z.2)
  rw [T,Measure.map_id] at Q
  change μ.map (fun z ↦ (e.symm (e z),e.symm (U (e z)))) = π at Q
  simpa only [MeasurableEquiv.symm_apply_apply] using Q

theorem confined_optimalHilbertPair (hK : IsCompact K) (p : ProbabilityMeasure (ConfinedTriple K))
    {f g : ConfinedTriple K → K} (hf : Continuous f) (hg : Continuous g)
    (op : tripleQuad p f g =
      confinedProbabilityDist (tripleMarginal p f hf) (tripleMarginal p g hg)^2) :
    let F (z : ConfinedTriple K) := (coordHilbert q (tripleAmbient f z),coordHilbert q (tripleAmbient g z))
    let π := (p : Measure (ConfinedTriple K)).map F
    IsProbabilityMeasure π ∧ AmbientOptimalSquared π ∧
      (∀ᵐ z ∂π, z ∈ (coordHilbert q '' K) ×ˢ (coordHilbert q '' K)) ∧
      π.map Prod.fst = (confinedLaw (tripleMarginal p f hf)).map (coordHilbert q) ∧
      π.map Prod.snd = (confinedLaw (tripleMarginal p g hg)).map (coordHilbert q) := by
  let e := coordHilbert q
  let F (z : ConfinedTriple K) := (tripleAmbient f z,tripleAmbient g z)
  let π := (p : Measure (ConfinedTriple K)).map F
  have fM : Measurable (tripleAmbient f) := measurable_subtype_coe.comp hf.measurable
  have gM : Measurable (tripleAmbient g) := measurable_subtype_coe.comp hg.measurable
  have FM : Measurable F := fM.prodMk gM
  haveI : IsProbabilityMeasure π := ⟨by
    rw [show π = _ from rfl,Measure.map_apply FM MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have p1 : π.map Prod.fst = confinedLaw (tripleMarginal p f hf) := by
    rw [show π = _ from rfl,Measure.map_map measurable_fst FM]
    exact tripleAmbient_map p hf
  have p2 : π.map Prod.snd = confinedLaw (tripleMarginal p g hg) := by
    rw [show π = _ from rfl,Measure.map_map measurable_snd FM]
    exact tripleAmbient_map p hg
  have c := confined_quad_ambient_pair hK p hf hg op
  have l := confined_pair_hilbert_lift (π:=π) (by rw [p1,p2]; exact c)
  have epair : π.map (Prod.map e e) = (p : Measure (ConfinedTriple K)).map
      (fun z ↦ (e (tripleAmbient f z),e (tripleAmbient g z))) :=
    Measure.map_map (e.measurable.prodMap e.measurable) FM
  have mF' : Measurable (fun z : ConfinedTriple K ↦ (e (tripleAmbient f z),e (tripleAmbient g z))) :=
    (e.measurable.comp fM).prodMk (e.measurable.comp gM)
  refine ⟨⟨by rw [Measure.map_apply mF' MeasurableSet.univ,preimage_univ,measure_univ]⟩,?_,?_,?_,?_⟩
  · rw [← epair]; exact l.1
  · apply (ae_map_iff (p:=fun z : H × H ↦ z ∈ (e '' K) ×ˢ (e '' K))
      mF'.aemeasurable ((hK.image coordHilbert_continuous).measurableSet.prod
        (hK.image coordHilbert_continuous).measurableSet)).2
    exact ae_of_all _ (fun z ↦ ⟨mem_image_of_mem _ (f z).property,mem_image_of_mem _ (g z).property⟩)
  · rw [← epair]; exact l.2.1.trans (congrArg (fun z : Measure Y ↦ z.map e) p1)
  · rw [← epair]; exact l.2.2.trans (congrArg (fun z : Measure Y ↦ z.map e) p2)

theorem triple_graph_map_ae {p : ProbabilityMeasure (ConfinedTriple K)}
    {f g : ConfinedTriple K → K} (hf : Continuous f) (hg : Continuous g)
    {μ : Measure H} {U : H → H} (mU : Measurable U)
    (graph : μ.map (fun z ↦ (z,U z)) = (p : Measure (ConfinedTriple K)).map
      (fun z ↦ (coordHilbert q (tripleAmbient f z),coordHilbert q (tripleAmbient g z)))) :
    ∀ᵐ z ∂(p : Measure (ConfinedTriple K)),
      U (coordHilbert q (tripleAmbient f z)) = coordHilbert q (tripleAmbient g z) := by
  let e := coordHilbert q
  have F : Measurable (fun z : ConfinedTriple K ↦
      (e (tripleAmbient f z),e (tripleAmbient g z))) :=
    (e.measurable.comp (measurable_subtype_coe.comp hf.measurable)).prodMk
    (e.measurable.comp (measurable_subtype_coe.comp hg.measurable))
  apply ae_of_ae_map (f:=fun z ↦ (e (tripleAmbient f z),e (tripleAmbient g z)))
    (p:=fun z : H × H ↦ U z.1 = z.2) F.aemeasurable
  rw [← graph]
  exact (ae_map_iff (p:=fun z : H × H ↦ U z.1 = z.2) (measurable_id.prodMk mU).aemeasurable
    (measurableSet_eq_fun (mU.comp measurable_fst) measurable_snd)).2 (ae_of_all _ (fun _ ↦ rfl))

#print axioms confined_optimalHilbertPair
#print axioms triple_graph_map_ae
#print axioms tripleAmbient_map
#print axioms confined_quad_ambient_pair
#print axioms confined_pair_hilbert_lift
#print axioms confined_graphLaw_coordinates
#print axioms confined_graphPair_coordinates
end
end WassersteinHarmonicMapUniqueness
