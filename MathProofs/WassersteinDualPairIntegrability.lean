import MathProofs.WassersteinKernelDualAction

/-! The remaining integrability bounds follow from bounded tests,
compactness of the target law space, and the measurable kernel. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (SourceEuclidean d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)
local notation "U" => Measure.restrict ℒ Ω

theorem confined_metric_sq_bounded (hK : IsCompact K) (k0 : K.Nonempty) :
    ∃ B ≥ 0, ∀ u v : ProbabilityMeasure K, confinedProbabilityDist u v^2 ≤ B := by
  let P (z : Y×Y) := ∑ j : Fin q, (z.1 j-z.2 j)^2
  have cP : Continuous P := continuous_finset_sum _ (fun j _ ↦
    (((continuous_apply j).comp continuous_fst).sub ((continuous_apply j).comp continuous_snd)).pow 2)
  obtain ⟨B,bb⟩ := (hK.prod hK).exists_bound_of_continuousOn cP.continuousOn
  have B0 : 0 ≤ B := by
    obtain ⟨u,hu⟩ := k0
    exact (norm_nonneg (P (u,u))).trans (bb _ ⟨hu,hu⟩)
  refine ⟨B,B0,?_⟩
  intro u v
  obtain ⟨π,pπ,pa,pb,pc⟩ := confined_optimal_quadratic_coupling hK u v
  letI := pπ
  have ak (a : ProbabilityMeasure K) : ∀ᵐ x ∂confinedLaw a, x ∈ K :=
    ((MeasurableEmbedding.subtype_coe hK.measurableSet).ae_map_iff (μ:=(a : Measure K))
      (p:=fun x ↦ x ∈ K)).2 (ae_of_all _ (fun x : K ↦ x.property))
  have a1 : ∀ᵐ z ∂π, z.1 ∈ K := ae_of_ae_map (p:=fun x ↦ x ∈ K)
    measurable_fst.aemeasurable (pa.symm ▸ ak u)
  have a2 : ∀ᵐ z ∂π, z.2 ∈ K := ae_of_ae_map (p:=fun x ↦ x ∈ K)
    measurable_snd.aemeasurable (pb.symm ▸ ak v)
  have L : (∫⁻ z, quadraticCost z ∂π) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ _:Y×Y, ENNReal.ofReal B ∂π := lintegral_mono_ae (by
        filter_upwards [a1,a2] with z h1 h2
        exact ENNReal.ofReal_le_ofReal ((le_abs_self (P z)).trans
          (by simpa only [Real.norm_eq_abs] using bb z ⟨h1,h2⟩)))
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]
  rw [pc,confined_wassersteinSquared_eq_ofReal hK] at L
  exact (ENNReal.ofReal_le_ofReal_iff B0).mp L

theorem metricDualPair_integrable_of_uniform (hΩ : MeasurableSet Ω) [IsFiniteMeasure U]
    (F : X → X → ℝ) (mF : Measurable (fun p : X×X ↦ F p.1 p.2))
    {B : ℝ} (b0 : 0 ≤ B) (hb : ∀ x z, ‖F x z‖ ≤ B) (t : ℝ) :
    Integrable (metricDualPair Ω t F) (dualPairMeasure Ω) := by
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  haveI : IsFiniteMeasure (dualPairMeasure Ω) := inferInstanceAs (IsFiniteMeasure ((U).prod V))
  let S : Set (X×X) := {p | p.1+t • p.2 ∈ Ω}
  have mS : MeasurableSet S := (measurable_fst.add (measurable_snd.const_smul t)) hΩ
  have eq : metricDualPair Ω t F = S.indicator (fun p : X×X ↦ F p.1 p.2) := by
    funext p
    by_cases h : p.1+t • p.2 ∈ Ω <;> simp [metricDualPair,S,h]
  rw [eq]
  exact Integrable.of_bound (μ:=dualPairMeasure Ω) (mF.indicator mS).aestronglyMeasurable B
    (ae_of_all _ fun p ↦ by
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp]; exact hb p.1 p.2
      · rw [indicator_of_notMem hp,norm_zero]; exact b0)

theorem forwardKernelDQ_swapped_integrable (hΩ : MeasurableSet Ω) [IsFiniteMeasure U]
    (κ : Kernel X Y) [IsMarkovKernel κ] {f : X → X×Y → ℝ}
    (mf : Measurable (fun p : X×(X×Y) ↦ f p.1 p.2))
    {B : ℝ} (bd : ∀ᵐ z ∂V, ∀ p, ‖f z p‖ ≤ B) {t : ℝ} (ht : 0<t) :
    Integrable (fun p : X×X ↦ forwardKernelDQ Ω κ f t p.swap) (dualPairMeasure Ω) := by
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact d).measure_lt_top⟩
  haveI : IsFiniteMeasure (dualPairMeasure Ω) := inferInstanceAs (IsFiniteMeasure ((U).prod V))
  have m := forwardKernelDQ_meas κ hΩ mf t
  apply Integrable.of_bound (m.comp measurable_swap).aestronglyMeasurable ((2*B)/t)
  have bd' : ∀ᵐ p : X×X ∂dualPairMeasure Ω, ∀ y, ‖f p.2 y‖ ≤ B :=
    (Measure.quasiMeasurePreserving_snd (μ:=U) (ν:=V)).ae bd
  filter_upwards [bd'] with p hp
  change ‖forwardKernelDQ Ω κ f t p.swap‖ ≤ (2*B)/t
  by_cases hx : p.1+t • p.2 ∈ Ω
  · simp only [forwardKernelDQ,Prod.swap,indicator_of_mem hx,norm_div,Real.norm_of_nonneg ht.le]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (dualKernelTest_norm κ hp p.1 (p.1+t • p.2)) (dualKernelTest_norm κ hp p.1 p.1))
  · have hB := (norm_nonneg _).trans (hp (p.1,(0:Y)))
    simp only [forwardKernelDQ,Prod.swap,indicator_of_notMem hx,norm_zero]
    positivity

theorem actual_metricDual_integrable (hΩ : MeasurableSet Ω)
    (a : X → ProbabilityMeasure K) (κ : Kernel X Y) [IsMarkovKernel κ]
    (matchLaw : ∀ x ∈ Ω, κ x = confinedLaw (a x))
    (φ : Fin d → X×Y → ℝ) (G : X×Y → Fin d → H)
    (iN : Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure Ω))
    (t : ℝ) (iΔ : Integrable (fun p : X×X ↦ forwardKernelDQ Ω κ
      (kernelJointDirectionalTest φ) t p.swap) (dualPairMeasure Ω)) :
    Integrable (metricDualPair Ω t (fun x z ↦ metricDualDelta a (metricLiftTest φ) t x z -
      metricDualNorm a (metricLiftGradient G) x z)) (dualPairMeasure Ω) := by
  let F (p : X×X) := forwardKernelDQ Ω κ (kernelJointDirectionalTest φ) t p.swap
  let N := metricDualPair Ω t (kernelDualPenalty κ G)
  have iN' : Integrable N (dualPairMeasure Ω) := by
    let P : Set (X×X) := {p | p.1+t • p.2 ∈ Ω}
    have eq : N = P.indicator (fun p ↦ kernelDualPenalty κ G p.1 p.2) := by
      funext p; by_cases B : p.1+t • p.2 ∈ Ω <;> simp [N,metricDualPair,P,B]
    rw [eq]
    exact iN.indicator ((measurable_fst.add (measurable_snd.const_smul t)) hΩ)
  refine (iΔ.sub iN').congr ?_
  have ix : ∀ᵐ p : X×X ∂dualPairMeasure Ω, p.1 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst (μ:=U) (ν:=V)).ae (ae_restrict_mem hΩ)
  filter_upwards [ix] with p hp
  by_cases h : p.1+t • p.2 ∈ Ω
  · simp only [Pi.sub_apply,metricDualPair,indicator_of_mem h,F,N,forwardKernelDQ,Prod.swap]
    simp only [metricDualDelta,metricLiftTest,metricDualNorm,metricLiftGradient,MeasurableEquiv.symm_apply_apply,
        dualKernelTest,kernelDualPenalty,matchLaw p.1 hp,matchLaw _ h]
  · simp only [Pi.sub_apply,metricDualPair,indicator_of_notMem h,F,N,forwardKernelDQ,Prod.swap,_root_.sub_self]

#print axioms confined_metric_sq_bounded
#print axioms metricDualPair_integrable_of_uniform
#print axioms forwardKernelDQ_swapped_integrable
#print axioms actual_metricDual_integrable
end
end WassersteinHarmonicMapUniqueness
