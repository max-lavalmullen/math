import MathProofs.WassersteinConfinedMetric
import MathProofs.WassersteinPowerNoise
import MathProofs.WassersteinPowerDilation

/-! Linear convex blending with independent AC noise remains in
the compact target and converges in its actual Wasserstein metric. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q
local notation "ℒ" => (volume : Measure Y)

theorem exists_confined_ac_law (hK : IsCompact K) (v0 : ℒ K ≠ 0) :
    ∃ b : ProbabilityMeasure K, confinedLaw b ≪ ℒ := by
  let f : K → Y := Subtype.val
  let v : Measure K := (ℒ).comap f
  have em : MeasurableEmbedding f := .subtype_coe hK.measurableSet
  have eq : v univ = ℒ K := by
    change ((ℒ).comap f) univ = ℒ K
    rw [em.comap_apply,image_univ,Subtype.range_coe]
  have vt : v univ ≠ ⊤ := eq.trans_ne hK.measure_lt_top.ne
  have vn : v univ ≠ 0 := eq.trans_ne v0
  let b : ProbabilityMeasure K :=
    ⟨(v univ)⁻¹ • v,⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel vn vt]⟩⟩
  refine ⟨b,?_⟩
  have e : v.map f = (ℒ).restrict K := by rw [show v = _ from rfl,em.map_comap,Subtype.range_coe]
  change (((v univ)⁻¹ • v).map f) ≪ ℒ
  rw [Measure.map_smul,e]
  exact smul_absolutelyContinuous.trans (Measure.restrict_le_self (μ:=ℒ) (s:=K)).absolutelyContinuous

def noisyBlendMap (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (z : K×K) : K :=
  ⟨(1-t) • z.1.val+t • z.2.val,
    cK z.1.property z.2.property (sub_nonneg.mpr ht.2) ht.1 (by ring)⟩

theorem noisyBlendMap_cont (cK : Convex ℝ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Continuous (noisyBlendMap cK ht) := by
  apply Continuous.subtype_mk
  exact (continuous_const.smul (continuous_subtype_val.comp continuous_fst)).add
    (continuous_const.smul (continuous_subtype_val.comp continuous_snd))

def noisyBlendLaw (a b : ProbabilityMeasure K) (cK : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ProbabilityMeasure K :=
  let m : ProbabilityMeasure (K×K) := ⟨(a : Measure K).prod (b : Measure K),inferInstance⟩
  m.map (noisyBlendMap_cont cK ht).measurable.aemeasurable

theorem confinedLaw_noisyBlend (a b : ProbabilityMeasure K) (cK : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    confinedLaw (noisyBlendLaw a b cK ht) =
      lawPlusNoise (dilatedLaw (1-t) (confinedLaw a)) (dilatedLaw t (confinedLaw b)) := by
  let l (x : K) : Y := (1-t) • x.val
  let r (x : K) : Y := t • x.val
  have ml : Measurable l := (measurable_const_smul _).comp measurable_subtype_coe
  have mr : Measurable r := (measurable_const_smul _).comp measurable_subtype_coe
  change (Measure.map (noisyBlendMap cK ht) ((a : Measure K).prod (b : Measure K))).map
    Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe (noisyBlendMap_cont cK ht).measurable]
  unfold lawPlusNoise dilatedLaw confinedLaw
  rw [Measure.map_map (measurable_const_smul _) measurable_subtype_coe,
    Measure.map_map (measurable_const_smul _) measurable_subtype_coe]
  change _ = (((a : Measure K).map l).prod ((b : Measure K).map r)).map _
  rw [Measure.map_prod_map _ _ ml mr,
    Measure.map_map (measurable_fst.add measurable_snd) (ml.prodMap mr)]
  rfl

theorem noisyBlendLaw_ac (a b : ProbabilityMeasure K) (cK : Convex ℝ K) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (tp : 0 < t) (acb : confinedLaw b ≪ ℒ) :
    confinedLaw (noisyBlendLaw a b cK ht) ≪ ℒ := by
  rw [confinedLaw_noisyBlend]
  haveI : IsFiniteMeasure (dilatedLaw t (confinedLaw b)) := inferInstanceAs (IsFiniteMeasure ((confinedLaw b).map _))
  apply lawPlusNoise_absolutelyContinuous
  exact (acb.map (measurable_const_smul _)).trans (quasiMeasurePreserving_smul ℒ tp.ne').absolutelyContinuous

theorem noisyBlendLaw_transport_bound (hK : IsCompact K) (R : ℝ) (R0 : 0 ≤ R)
    (hb : ∀ x ∈ K, dist x (0:Y) ≤ R) (a b : ProbabilityMeasure K) (cK : Convex ℝ K)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    confinedProbabilityDist a (noisyBlendLaw a b cK ht) ^ 2 ≤ (q:ℝ)*(2*R)^2*t^2 := by
  let μ := (a : Measure K).prod (b : Measure K)
  let F (z : K×K) : Y×Y := (z.1.val,(noisyBlendMap cK ht z).val)
  have mF : Measurable F := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp (noisyBlendMap_cont cK ht).measurable)
  let p := μ.map F
  have l : p.map Prod.fst = confinedLaw a := by
    rw [show p = _ from rfl,Measure.map_map measurable_fst mF,confinedLaw,
      show Prod.fst ∘ F = Subtype.val ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_subtype_coe measurable_fst,Measure.map_fst_prod]
    change Measure.map Subtype.val (((b:Measure K) univ) • (a:Measure K)) = _
    rw [measure_univ,one_smul]
  have r : p.map Prod.snd = confinedLaw (noisyBlendLaw a b cK ht) := by
    change (μ.map F).map Prod.snd = (μ.map (noisyBlendMap cK ht)).map Subtype.val
    rw [Measure.map_map measurable_snd mF,Measure.map_map measurable_subtype_coe (noisyBlendMap_cont cK ht).measurable]
    rfl
  have B : (∫⁻ z, quadraticCost z ∂p) ≤ ENNReal.ofReal ((q:ℝ)*(2*R)^2*t^2) := by
    rw [show p = _ from rfl,lintegral_map (quadraticCost_measurable q) mF]
    have h (z : K×K) : quadraticCost (F z) ≤ ENNReal.ofReal ((q:ℝ)*(2*R)^2*t^2) := by
      have eq : F z = (z.1.val,(1-t) • z.1.val+t • z.2.val) := rfl
      rw [eq]
      have ds : dist z.1.val ((1-t) • z.1.val+t • z.2.val) ≤ 2*R*t := by
        rw [dist_eq_norm,show z.1.val-((1-t) • z.1.val+t • z.2.val) = t • (z.1.val-z.2.val) by module,
          norm_smul,Real.norm_of_nonneg ht.1,mul_comm (2*R) t]
        have D : ‖z.1.val-z.2.val‖ ≤ 2*R := by
          rw [← dist_eq_norm]
          exact (dist_triangle_right _ _ (0:Y)).trans (by linarith [hb _ z.1.property,hb _ z.2.property])
        exact mul_le_mul_of_nonneg_left D ht.1
      have nn : 0 ≤ 2*R*t := mul_nonneg (mul_nonneg (by norm_num) R0) ht.1
      exact (quadraticCost_le_of_dist_le nn ds).trans_eq (by congr 1; ring)
    refine (lintegral_mono h).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  have W : wassersteinSquared (confinedLaw a) (confinedLaw (noisyBlendLaw a b cK ht)) ≤ ∫⁻ z, quadraticCost z ∂p := by
    unfold wassersteinSquared
    exact iInf_le (fun j : {v : Measure (Y×Y) // v.map Prod.fst = confinedLaw a ∧
      v.map Prod.snd = confinedLaw (noisyBlendLaw a b cK ht)} ↦ ∫⁻ z,quadraticCost z ∂j.val) ⟨p,l,r⟩
  rw [confined_wassersteinSquared_eq_ofReal hK] at W
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (q:ℝ)*(2*R)^2*t^2)).mp (W.trans B)

#print axioms exists_confined_ac_law
#print axioms confinedLaw_noisyBlend
#print axioms noisyBlendLaw_ac
#print axioms noisyBlendLaw_transport_bound
end
end WassersteinHarmonicMapUniqueness
