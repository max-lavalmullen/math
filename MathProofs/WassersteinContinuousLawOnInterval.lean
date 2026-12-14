import MathProofs.WassersteinCompactLawSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Dense scalar moments reconstruct one continuous probability curve on an
entire closed interval, not merely an endpoint representative. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem closed_interval_in_closure_of_ae {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hS : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), t ∈ S) :
    Icc a b ⊆ closure (Ioc a b ∩ S) := by
  let C := closure (Ioc a b ∩ S)
  have h : Ioo a b ⊆ C := by
    intro t ht
    by_contra hn
    let U := Ioo a b ∩ Cᶜ
    have Uo : IsOpen U := isOpen_Ioo.inter isClosed_closure.isOpen_compl
    have Up : 0 < (volume : Measure ℝ) U := Uo.measure_pos _ ⟨t,ht,hn⟩
    have sub : U ⊆ Ioc a b := fun _ h ↦ ⟨h.1.1,h.1.2.le⟩
    have ha : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), t ∉ U := by
      filter_upwards [hS, ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx hJ
      exact fun hu ↦ hu.2 (subset_closure ⟨hJ,hx⟩)
    have hz : ((volume : Measure ℝ).restrict (Ioc a b)) U = 0 := by
      simpa only [not_not, setOf_mem_eq] using (ae_iff.mp ha)
    rw [Measure.restrict_apply Uo.measurableSet, inter_eq_self_of_subset_left sub] at hz
    exact (ne_of_gt Up) hz
  rw [← closure_Ioo hab.ne]
  exact closure_minimal h isClosed_closure

theorem continuousOn_eqOn_of_ae_interval {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {a b : ℝ} (hab : a < b) {f g : ℝ → Y}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : f =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] g) :
    EqOn f g (Icc a b) := by
  have H : Icc a b ⊆ closure (Ioc a b ∩ {t | f t = g t}) :=
    closed_interval_in_closure_of_ae hab h
  exact (show EqOn f g (Ioc a b ∩ {t | f t = g t}) from fun _ hx ↦ hx.2)
    |>.of_subset_closure hf hg
      (fun _ hx ↦ ⟨hx.1.1.le,hx.1.2⟩) H

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem compact_probability_continuous_moments_embedding {D : Set C(K,ℝ)} (dd : Dense D) :
    Topology.IsClosedEmbedding (fun (a : ProbabilityMeasure K) (r : D) ↦
      ∫ y, r.val y ∂(a : Measure K)) := by
  letI : CompactSpace (ProbabilityMeasure K) := compactSpace_weak_probability
  let E (a : ProbabilityMeasure K) (r : D) := ∫ y,r.val y ∂(a : Measure K)
  have ec : Continuous E := continuous_pi fun r ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact r.val)
  have ei : Function.Injective E := by
    intro a b eq
    haveI : IsProbabilityMeasure (a : Measure K) := a.property
    haveI : IsProbabilityMeasure (b : Measure K) := b.property
    apply Subtype.ext
    change (a : Measure K) = (b : Measure K)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let F (r : C(K,ℝ)) := ∫ y, r y ∂(a : Measure K)
    let G (r : C(K,ℝ)) := ∫ y, r y ∂(b : Measure K)
    have fc : Continuous F := LipschitzWith.continuous
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        simpa only [NNReal.coe_one, one_mul,dist_eq_norm] using
          probability_integral_dist_le_norm a x y)
    have gc : Continuous G := LipschitzWith.continuous
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        simpa only [NNReal.coe_one, one_mul,dist_eq_norm] using
          probability_integral_dist_le_norm b x y)
    have eq' : D ⊆ {r | F r = G r} := fun r hr ↦ congrFun eq ⟨r,hr⟩
    exact (closure_minimal eq' (isClosed_eq fc gc)) (dd f.toContinuousMap)
  exact ec.isClosedEmbedding ei

theorem probability_interval_of_continuous_moments {a b : ℝ} (hab : a < b)
    {D : Set C(K,ℝ)} (dd : Dense D)
    (μ : ℝ → ProbabilityMeasure K) (u : D → ℝ → ℝ)
    (cu : ∀ r, ContinuousOn (u r) (Icc a b))
    (same : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), ∀ r : D,
      (∫ y, r.val y ∂(μ t : Measure K)) = u r t) :
    ∃ β : ℝ → ProbabilityMeasure K, ContinuousOn β (Icc a b) ∧
      β =ᵐ[(volume : Measure ℝ).restrict (Ioc a b)] μ ∧
      ∀ t ∈ Icc a b, ∀ r : D, (∫ y, r.val y ∂(β t : Measure K)) = u r t := by
  classical
  let E (p : ProbabilityMeasure K) (r : D) := ∫ y,r.val y ∂(p : Measure K)
  let F (t : ℝ) (r : D) := u r t
  let J := Icc a b
  let S := {t | E (μ t) = F t}
  let R := F ⁻¹' range E ∩ J
  have emb : Topology.IsClosedEmbedding E := compact_probability_continuous_moments_embedding dd
  have cF : ContinuousOn F J := continuousOn_pi.2 cu
  have Rclosed : IsClosed R := by
    simpa only [R, inter_comm] using cF.preimage_isClosed_of_isClosed isClosed_Icc emb.isClosed_range
  have aeS : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), t ∈ S :=
    same.mono (fun t ht ↦ funext ht)
  have inR : J ⊆ R := (closed_interval_in_closure_of_ae hab aeS).trans
    (closure_minimal (fun t ht ↦ ⟨⟨μ t,ht.2⟩,⟨ht.1.1.le,ht.1.2⟩⟩) Rclosed)
  let β (t : ℝ) := if ht : t ∈ J then (inR ht).1.choose else μ t
  have eq : EqOn (E ∘ β) F J := by
    intro t ht
    exact (show E (β t) = F t from by rw [show β t = _ from dif_pos ht]; exact (inR ht).1.choose_spec)
  refine ⟨β,emb.isEmbedding.continuousOn_iff.mpr (cF.congr eq),?_,?_⟩
  · filter_upwards [aeS,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht hi
    exact emb.isEmbedding.injective ((eq ⟨hi.1.le,hi.2⟩).trans ht.symm)
  · exact fun t ht r ↦ congrFun (eq ht) r

#print axioms closed_interval_in_closure_of_ae
#print axioms continuousOn_eqOn_of_ae_interval
#print axioms compact_probability_continuous_moments_embedding
#print axioms probability_interval_of_continuous_moments
end
end WassersteinHarmonicMapUniqueness
