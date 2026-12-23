import MathProofs.WassersteinConfinedChartTriple
import MathProofs.WassersteinConfinedPowerEVI

/-! Discharging the regular optimal-map premise for the exact confined
manuscript EVI, in the original coordinates and for the same triple. -/
open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒY" => (volume : Measure Y)
local notation "ℒH" => (volume : Measure H)

abbrev fromHilbert (U : H → H) (z : Y) : Y := (coordHilbert q).symm (U (coordHilbert q z))

theorem fromHilbert_measurable {U : H → H} (mU : Measurable U) : Measurable (fromHilbert U) :=
  (coordHilbert q).symm.measurable.comp (mU.comp (coordHilbert q).measurable)

theorem fromHilbert_mix (U V : H → H) (s t : ℝ) :
    fromHilbert (fun z ↦ s • U z+t • V z) = fun z ↦ s • fromHilbert U z+t • fromHilbert V z := by
  funext z
  change (EuclideanSpace.equiv (Fin q) ℝ) (s • U (coordHilbert q z)+t • V (coordHilbert q z)) =
    s • (EuclideanSpace.equiv (Fin q) ℝ) (U (coordHilbert q z))+
      t • (EuclideanSpace.equiv (Fin q) ℝ) (V (coordHilbert q z))
  rw [map_add,map_smul,map_smul]

theorem symm_positive_mix {A B : H →L[ℝ] H} (hA : StrictSymmetricDifferential A)
    (hB : StrictSymmetricDifferential B) {t : ℝ} (ht : t ∈ Icc 0 1) :
    StrictSymmetricDifferential ((1-t) • A+t • B) := by
  refine ⟨?_,?_⟩
  · intro v w
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hA.1 v w,hB.1 v w]
  · intro w hw
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_right,real_inner_smul_right]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa using hA.2 w hw
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hA.2 w hw).le)
        (mul_pos h (hB.2 w hw))

theorem confined_pull_power_jacobian {μ : Measure Y} [IsFiniteMeasure μ] {a : ProbabilityMeasure K}
    (acμ : μ ≪ ℒY) (acν : confinedLaw a ≪ ℒY) (U : H → H) (mU : Measurable U)
    (A : H → H →L[ℝ] H) (mA : Measurable A)
    (pu : (μ.map (coordHilbert q)).map U = (confinedLaw a).map (coordHilbert q))
    (pA : ∀ᵐ z ∂μ.map (coordHilbert q), StrictSymmetricDifferential (A z))
    (rn : ∀ᵐ z ∂μ.map (coordHilbert q),
      ((confinedLaw a).map (coordHilbert q)).rnDeriv ℒH (U z) * ENNReal.ofReal |(A z).det| =
        (μ.map (coordHilbert q)).rnDeriv ℒH z) :
    ConfinedPowerPushJacobian μ a (fromHilbert U) (fun z ↦ (jacobianMatrix (A (coordHilbert q z))).det) := by
  let e := coordHilbert q
  have pos : ∀ᵐ z ∂μ, StrictSymmetricDifferential (A (e z)) :=
    (e.measurableEmbedding.ae_map_iff (μ:=μ) (p:=fun z ↦ StrictSymmetricDifferential (A z))).1 pA
  have m : Measurable (fun z ↦ (jacobianMatrix (A (coordHilbert q z))).det) := by
    simp only [jacobianMatrix_det]
    exact ContinuousLinearMap.continuous_det.measurable.comp (mA.comp e.measurable)
  have pus : μ.map (fromHilbert U) = confinedLaw a := confined_graphLaw_coordinates mU pu
  refine ⟨fromHilbert_measurable mU,m,pus,acν,pos.mono (fun z hz ↦ (jacobianMatrix_posDef _ hz).det_pos),?_⟩
  have I := coord_pull_jacobian_rn acμ acν U mU (fun z ↦ |(A z).det|) pu rn
  filter_upwards [I,pos] with z iz pz
  have dp := (jacobianMatrix_posDef _ pz).det_pos
  rw [jacobianMatrix_det] at dp ⊢
  change 0 < (A (coordHilbert q z)).det at dp
  change (confinedLaw a).rnDeriv ℒY (fromHilbert U z) *
    ENNReal.ofReal |(A (coordHilbert q z)).det| = μ.rnDeriv ℒY z at iz
  rwa [abs_of_pos dp] at iz

theorem confined_regularJacobianInput_actual (hK : IsCompact K) (k0 : K.Nonempty)
    (cK : Convex ℝ K) : ConfinedRegularJacobianInput cK := by
  intro a x y ha hx hy
  obtain ⟨p,op⟩ := exists_optimal_common_base_triple hK a x y
  obtain ⟨opA,opX,opY,cX,cY⟩ := op
  have cX' : tripleQuad p tripleBase tripleLeft =
      confinedProbabilityDist (tripleMarginal p tripleBase tripleBase_continuous)
        (tripleMarginal p tripleLeft tripleLeft_continuous)^2 := by
    rw [opA,opX,confinedProbabilityDist_comm hK k0 a x,← cX]
    apply integral_congr_ae
    exact ae_of_all _ (fun z ↦ coordQuad_comm _ _)
  have cY' : tripleQuad p tripleBase tripleRight =
      confinedProbabilityDist (tripleMarginal p tripleBase tripleBase_continuous)
        (tripleMarginal p tripleRight tripleRight_continuous)^2 := by rw [opA,opY,cY]
  let e := coordHilbert q
  have cH := hK.image (coordHilbert_continuous (q:=q))
  have PX := confined_optimalHilbertPair hK p tripleBase_continuous tripleLeft_continuous cX'
  have PY := confined_optimalHilbertPair hK p tripleBase_continuous tripleRight_continuous cY'
  let π := (p : Measure (ConfinedTriple K)).map
    (fun z ↦ (e (tripleAmbient tripleBase z),e (tripleAmbient tripleLeft z)))
  let σ := (p : Measure (ConfinedTriple K)).map
    (fun z ↦ (e (tripleAmbient tripleBase z),e (tripleAmbient tripleRight z)))
  obtain ⟨pπ,pop,pK,p1,p2⟩ := PX
  obtain ⟨pσ,sop,sK,s1,s2⟩ := PY
  letI : IsProbabilityMeasure π := pπ
  letI : IsProbabilityMeasure σ := pσ
  change π.map Prod.fst = _ at p1
  change π.map Prod.snd = _ at p2
  change σ.map Prod.fst = _ at s1
  change σ.map Prod.snd = _ at s2
  rw [opA] at p1 s1
  rw [opX] at p2
  rw [opY] at s2
  have acH (v : ProbabilityMeasure K) (h : confinedLaw v ≪ ℒY) :
      (confinedLaw v).map e ≪ ℒH := by
    rw [← (coordHilbert_preserving (q:=q)).map_eq]
    exact e.measurableEmbedding.absolutelyContinuous_map h
  obtain ⟨U,V,A,B,mU,mV,mA,mB,u1,v1,uG,vG,pos,rnU,rnV,rnW⟩ :=
    common_optimal_map_jacobians (π:=π) (σ:=σ) cH pK sK pop sop (s1.trans p1.symm)
      (p1.symm ▸ acH a ha) (p2.symm ▸ acH x hx) (s2.symm ▸ acH y hy)
  rw [p1,p2] at u1 rnU
  rw [p1,s2] at v1 rnV
  rw [p1] at uG vG pos rnW
  have J1 := confined_pull_power_jacobian ha hx U mU A mA u1 (pos.mono (fun _ h ↦ h.1)) rnU
  have J2 := confined_pull_power_jacobian ha hy V mV B mB v1 (pos.mono (fun _ h ↦ h.2)) rnV
  have pu := triple_graph_map_ae tripleBase_continuous tripleLeft_continuous mU uG
  have pv := triple_graph_map_ae tripleBase_continuous tripleRight_continuous mV vG
  refine ⟨p,fromHilbert U,fromHilbert V,(fun z ↦ jacobianMatrix (A (e z))),
    (fun z ↦ jacobianMatrix (B (e z))),⟨opA,opX,opY,cX,cY⟩,?_,J1,J2,?_⟩
  · exact (e.measurableEmbedding.ae_map_iff.1 pos).mono
      (fun z h ↦ ⟨jacobianMatrix_posDef _ h.1,jacobianMatrix_posDef _ h.2⟩)
  · intro t ht
    let W (z : H) := (1-t) • U z+t • V z
    let D (z : H) := (1-t) • A z+t • B z
    let b := tripleInterpolatedLaw p cK ht
    have mW : Measurable W := (mU.const_smul (1-t)).add (mV.const_smul t)
    have mD : Measurable D := (mA.const_smul (1-t)).add (mB.const_smul t)
    have mBase : Measurable (tripleAmbient (K:=K) tripleBase) :=
      measurable_subtype_coe.comp tripleBase_continuous.measurable
    have wpush : ((confinedLaw a).map e).map W = (confinedLaw b).map e := by
      rw [← opA,← tripleAmbient_map p tripleBase_continuous,Measure.map_map e.measurable mBase,
        Measure.map_map mW (e.measurable.comp mBase)]
      change _ = (confinedLaw (tripleMarginal p (tripleInterpolate cK ht) (tripleInterpolate_cont cK ht))).map e
      rw [← tripleAmbient_map p (tripleInterpolate_cont cK ht),
        Measure.map_map e.measurable (measurable_subtype_coe.comp (tripleInterpolate_cont cK ht).measurable)]
      apply Measure.map_congr
      filter_upwards [pu,pv] with z uz vz
      change W (e (tripleAmbient tripleBase z)) = e (tripleAmbient (tripleInterpolate cK ht) z)
      change U (e (tripleAmbient tripleBase z)) = e (tripleAmbient tripleLeft z) at uz
      change V (e (tripleAmbient tripleBase z)) = e (tripleAmbient tripleRight z) at vz
      dsimp only [W]
      rw [uz,vz]
      change (1-t) • e (tripleAmbient tripleLeft z)+t • e (tripleAmbient tripleRight z) =
        (EuclideanSpace.equiv (Fin q) ℝ).symm ((1-t) • tripleAmbient tripleLeft z+t • tripleAmbient tripleRight z)
      rw [map_add,map_smul,map_smul]
      rfl
    have r := rnW t ht
    change ((confinedLaw a).map e).map W ≪ ℒH ∧ _ at r
    rw [wpush] at r
    have acb : confinedLaw b ≪ ℒY := by
      have HH := e.symm.measurableEmbedding.absolutelyContinuous_map r.1
      rw [Measure.map_map e.symm.measurable e.measurable,MeasurableEquiv.symm_comp_self,Measure.map_id,
        (coordHilbert_preserving (q:=q)).symm.map_eq] at HH
      exact HH
    have J := confined_pull_power_jacobian ha acb W mW D mD wpush
      (pos.mono (fun z h ↦ symm_positive_mix h.1 h.2 ht)) r.2
    rw [show fromHilbert W = _ from fromHilbert_mix U V (1-t) t] at J
    simpa only [D,jacobianMatrix_mix] using J

theorem confined_manuscript_EVI_semigroup
    (hq : 0 < q) (hK : IsCompact K) (k0 : K.Nonempty) (cK : Convex ℝ K) :
    ∃ S : ℝ → ProbabilityMeasure K → ProbabilityMeasure K,
      (∀ a, Continuous (fun t ↦ S t a)) ∧ (∀ a, S 0 a = a) ∧
      IntegratedEVI (fun a b ↦ confinedProbabilityDist a b^2)
        (confinedPowerEnergy (confinedManuscriptβ q)) S ∧
      (∀ t ≥ (0:ℝ), ∀ a b, confinedProbabilityDist (S t a) (S t b) ≤ confinedProbabilityDist a b) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ a, S (s+t) a = S s (S t a)) ∧
      ∀ a, AntitoneOn (fun t ↦ confinedPowerEnergy (confinedManuscriptβ q) (S t a)) (Ici 0) :=
  confined_manuscript_EVI_semigroup_of_jacobians hq hK k0 cK (confined_regularJacobianInput_actual hK k0 cK)

#print axioms confined_pull_power_jacobian
#print axioms confined_regularJacobianInput_actual
#print axioms confined_manuscript_EVI_semigroup
end
end WassersteinHarmonicMapUniqueness
