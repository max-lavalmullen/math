import MathProofs.WassersteinCompactWeakToTransport
import MathProofs.WassersteinMetricTriangle
import MathProofs.WassersteinObservableWeakLimit
import Mathlib.Topology.TietzeExtension

/-! The paper's ambient quadratic cost induces a genuine compact metric
on laws on the compact target, with their original weak topology. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {K : Set (Coord q)}
local notation "Y" => Coord q

def confinedLaw (a : ProbabilityMeasure K) : Measure Y := (a : Measure K).map Subtype.val

instance confinedLaw_isProbability (a : ProbabilityMeasure K) : IsProbabilityMeasure (confinedLaw a) :=
  (a.map measurable_subtype_coe.aemeasurable).property

def confinedProbabilityDist (a b : ProbabilityMeasure K) : ℝ :=
  (wassersteinDistance (confinedLaw a) (confinedLaw b)).toReal

theorem confined_wassersteinSquared_ne_top (hK : IsCompact K) (a b : ProbabilityMeasure K) :
    wassersteinSquared (confinedLaw a) (confinedLaw b) ≠ ⊤ := by
  let F (z : K × K) : Y × Y := (z.1.val,z.2.val)
  have fM : Measurable F := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  let π := ((a : Measure K).prod (b : Measure K)).map F
  have h₁ : π.map Prod.fst = confinedLaw a := by
    rw [show π = _ from rfl,Measure.map_map measurable_fst fM,confinedLaw,
      show Prod.fst ∘ F = Subtype.val ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_subtype_coe measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have h₂ : π.map Prod.snd = confinedLaw b := by
    rw [show π = _ from rfl,Measure.map_map measurable_snd fM,confinedLaw,
      show Prod.snd ∘ F = Subtype.val ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_subtype_coe measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  obtain ⟨R,sub⟩ := (Metric.isBounded_iff_subset_ball (0:Y)).mp hK.isBounded
  let L := max R 0
  let B := ENNReal.ofReal ((q:ℝ)*(2*L)^2)
  have H : (∫⁻ z, quadraticCost z ∂π) ≤ B := by
    rw [show π = _ from rfl, lintegral_map (quadraticCost_measurable q) fM]
    calc
      _ ≤ ∫⁻ (_ : K×K), B ∂((a : Measure K).prod (b : Measure K)) := by
        apply lintegral_mono
        intro z
        apply quadraticCost_le_of_dist_le (show 0 ≤ 2*L by positivity)
        have s₁ := (show dist z.1.val (0:Y) < R from sub z.1.property).le.trans (le_max_left R 0)
        have s₂ := (show dist z.2.val (0:Y) < R from sub z.2.property).le.trans (le_max_left R 0)
        exact (dist_triangle_right _ _ (0:Y)).trans (by linarith)
      _ = B := by rw [lintegral_const,measure_univ,mul_one]
  have upper : wassersteinSquared (confinedLaw a) (confinedLaw b) ≤ ∫⁻ z, quadraticCost z ∂π :=
    by
      unfold wassersteinSquared
      let π' : {p : Measure (Y×Y) // p.map Prod.fst = confinedLaw a ∧
        p.map Prod.snd = confinedLaw b} := ⟨π,h₁,h₂⟩
      exact iInf_le (fun j : {p : Measure (Y×Y) // p.map Prod.fst = confinedLaw a ∧
        p.map Prod.snd = confinedLaw b} ↦ ∫⁻ z, quadraticCost z ∂j.val) π' 
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper.trans H)

theorem confined_wassersteinSquared_eq_ofReal (hK : IsCompact K) (a b : ProbabilityMeasure K) :
    wassersteinSquared (confinedLaw a) (confinedLaw b) =
      ENNReal.ofReal (confinedProbabilityDist a b ^ 2) := by
  let w := wassersteinSquared (confinedLaw a) (confinedLaw b)
  have wf := confined_wassersteinSquared_ne_top hK a b
  change w = ENNReal.ofReal ((w ^ (1/2:ℝ)).toReal ^ (2:ℕ))
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by norm_num) wf).ne,
    ← ENNReal.rpow_mul_natCast,show (1/2:ℝ)*(2:ℕ) = 1 by norm_num,ENNReal.rpow_one]

theorem confined_weak_iff_dist_tendsto_zero (hK : IsCompact K) (k0 : K.Nonempty)
    {I : Type*} {l : Filter I} (a : I → ProbabilityMeasure K) (b : ProbabilityMeasure K) :
    Tendsto a l (𝓝 b) ↔ Tendsto (fun i ↦ confinedProbabilityDist (a i) b) l (𝓝 0) := by
  constructor
  · intro weak
    have op := probability_pushforward_transport_of_weak_on_compact hK k0 a b weak
    have sq := ((@ENNReal.continuous_rpow_const (1/2:ℝ)).continuousAt.tendsto).comp op
    have lim := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
    have H : Tendsto (fun i ↦ wassersteinDistance (confinedLaw (a i)) (confinedLaw b)) l (𝓝 0) := by
      simpa only [Function.comp_apply,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2:ℝ))] using sq
    simpa only [Function.comp_apply,ENNReal.toReal_zero,confinedProbabilityDist] using lim.comp H
  · intro ds
    have W : Tendsto (fun i ↦ wassersteinSquared (confinedLaw (a i)) (confinedLaw b)) l (𝓝 0) := by
      simp_rw [confined_wassersteinSquared_eq_ofReal hK]
      have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ds.pow 2)
      simpa only [Function.comp_apply,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero] using H
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    obtain ⟨g,_,hg⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding hK.isClosed.isClosedEmbedding_subtypeVal
    have test := wassersteinSquared_tendsto_integral_bounded (fun i ↦ confinedLaw (a i)) (confinedLaw b) W g
    have e (m : ProbabilityMeasure K) : (∫ x,f x ∂(m : Measure K)) = ∫ x,g x ∂confinedLaw m := by
      rw [confinedLaw,(MeasurableEmbedding.subtype_coe hK.measurableSet).integral_map]
      exact congrArg (fun u : K → ℝ ↦ ∫ x,u x ∂(m : Measure K)) hg.symm
    simpa only [← e] using test

private theorem confined_squared_diagonal (μ : Measure (Coord q)) :
    wassersteinSquared μ μ = 0 := by
  let f (z : Coord q) := (z,z)
  have mf : Measurable f := measurable_id.prodMk measurable_id
  have h1 : (μ.map f).map Prod.fst = μ := by rw [Measure.map_map measurable_fst mf]; exact Measure.map_id
  have h2 : (μ.map f).map Prod.snd = μ := by rw [Measure.map_map measurable_snd mf]; exact Measure.map_id
  unfold wassersteinSquared
  apply le_antisymm _ (zero_le _)
  refine (iInf_le _ ⟨μ.map f,h1,h2⟩).trans_eq ?_
  let u (z : Coord q × Coord q) := ENNReal.ofReal (∑ j : Fin q, (z.1 j-z.2 j)^2)
  have mu : Measurable u := by
    unfold u
    exact (Finset.measurable_sum _ (fun j _ ↦
      (((measurable_pi_apply j).comp measurable_fst).sub
        ((measurable_pi_apply j).comp measurable_snd)).pow_const 2)).ennreal_ofReal
  change (∫⁻ z, u z ∂μ.map f) = 0
  rw [lintegral_map mu mf]
  simp [u,f]


def confinedWassersteinMetric (hK : IsCompact K) (k0 : K.Nonempty) : MetricSpace (ProbabilityMeasure K) :=
  MetricSpace.ofDistTopology confinedProbabilityDist
    (fun a ↦ by simp only [confinedProbabilityDist,wassersteinDistance,confined_squared_diagonal,
      ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1/2:ℝ)),ENNReal.toReal_zero])
    (fun a b ↦ by simp only [confinedProbabilityDist,wassersteinDistance,
      wassersteinSquared_symm (confinedLaw a) (confinedLaw b)])
    (fun a b c ↦ by
      apply ENNReal.toReal_le_add (wassersteinDistance_triangle _ _ _)
      · exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (confined_wassersteinSquared_ne_top hK a b)).ne
      · exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (confined_wassersteinSquared_ne_top hK b c)).ne)
    (fun s ↦ by
      constructor
      · intro op x hx
        by_contra! no
        have chooseY (n : ℕ) : ∃ y, confinedProbabilityDist x y < 1/((n:ℝ)+1) ∧ y ∉ s :=
          no _ (by positivity)
        choose y near out using chooseY
        have hZ : Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add
            (tendsto_const_nhds (x:=(1:ℝ))))
        have ds : Tendsto (fun n ↦ confinedProbabilityDist (y n) x) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZ
            (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
          simpa only [confinedProbabilityDist,wassersteinDistance,wassersteinSquared_symm (confinedLaw (y n)) (confinedLaw x)]
            using (near n).le
        have T := (confined_weak_iff_dist_tendsto_zero hK k0 y x).mpr ds
        obtain ⟨n,hn⟩ := (T.eventually (op.mem_nhds hx)).exists
        exact out n hn
      · intro h
        rw [isOpen_iff_mem_nhds]
        intro x hx
        obtain ⟨ε,ε0,hε⟩ := h x hx
        have L := (confined_weak_iff_dist_tendsto_zero hK k0 id x).mp tendsto_id
        have near := L.eventually_lt_const ε0
        filter_upwards [near] with y hy
        apply hε
        simpa only [confinedProbabilityDist,wassersteinDistance,wassersteinSquared_symm (confinedLaw x) (confinedLaw y)]
          using hy)
    (fun a b e ↦ by
      have z : wassersteinSquared (confinedLaw a) (confinedLaw b) = 0 := by
        rw [confined_wassersteinSquared_eq_ofReal hK,e,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]
      have H := wassersteinSquared_eq_zero_imp_eq _ _ z
      have em := MeasurableEmbedding.subtype_coe hK.measurableSet
      have e := congrArg (fun m : Measure Y ↦ m.comap (Subtype.val : K → Y)) H
      exact Subtype.ext (by simpa only [confinedLaw,em.comap_map] using e))

#print axioms confined_wassersteinSquared_ne_top
#print axioms confined_wassersteinSquared_eq_ofReal
#print axioms confined_weak_iff_dist_tendsto_zero
#print axioms confinedWassersteinMetric
end
end WassersteinHarmonicMapUniqueness
