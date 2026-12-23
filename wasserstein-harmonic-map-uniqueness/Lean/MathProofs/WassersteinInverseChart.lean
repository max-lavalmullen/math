import MathProofs.WassersteinMintyChart
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! Move ordinary derivatives within compact Minty charts to actual
transport maps defined on the base coordinate. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem finite_measure_ae_compact_cover
    (ρ : Measure E) [IsFiniteMeasure ρ] [InnerRegularCompactLTTop ρ]
    {s : Set E} (hs : MeasurableSet s) (cover : ∀ᵐ x ∂ρ, x ∈ s) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ s) ∧
      (∀ᵐ x ∂ρ, x ∈ ⋃ n, K n) := by
  have choice (n : ℕ) := hs.exists_isCompact_diff_lt (μ:=ρ) (measure_ne_top _ _)
    (ε := ((1/2:ℝ≥0∞)^n)) (pow_ne_zero _ (by norm_num))
  choose K Kh Kc Kε using choice
  refine ⟨K,Kc,Kh,?_⟩
  have le (n : ℕ) : ρ (s \ ⋃ n, K n) ≤ ((1/2:ℝ≥0∞)^n) :=
    (measure_mono (diff_subset_diff_right (subset_iUnion K n))).trans (Kε n).le
  have zero : ρ (s \ ⋃ n, K n) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    have L : Tendsto (fun n : ℕ ↦ (1/2:ℝ≥0∞)^n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds L le
  have aeC : ∀ᵐ x ∂ρ, x ∉ s \ ⋃ n, K n := by
    rw [ae_iff]
    change ρ {x | ¬x ∉ s \ ⋃ n, K n} = 0
    simpa only [not_not,setOf_mem_eq] using zero
  filter_upwards [cover,aeC] with x h hx
  by_contra nh; exact hx ⟨h,nh⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inverse_compact_chart_continuousOn {s : Set E} (hs : IsCompact s)
    {X : E → E} (hX : ContinuousOn X s) (hI : InjOn X s) :
    ContinuousOn (Function.invFunOn X s) (X '' s) := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let e := Equiv.Set.imageOfInjOn X s hI
  have ce : Continuous e :=
    (continuousOn_iff_continuous_restrict.mp hX).subtype_mk _
  let h := ce.homeoOfEquivCompactToT2
  have ch : Continuous (fun x : X '' s ↦ ((h.symm x : s) : E)) :=
    continuous_subtype_val.comp h.symm.continuous
  rw [continuousOn_iff_continuous_restrict]
  apply ch.congr
  intro x
  change (h.symm x).val = Function.invFunOn X s x.val
  apply hI ((h.symm x : s).property) ((Function.invFunOn_mem x.property))
  have eq := congrArg Subtype.val (h.apply_symm_apply x)
  exact eq.trans ((Function.invFunOn_eq x.property).symm)

omit [MeasurableSpace E] [BorelSpace E] in
theorem transport_derivative_on_inverse_chart {s : Set E} (hs : IsCompact s)
    {X Y T : E → E} (hX : ContinuousOn X s) (hI : InjOn X s)
    (eq : ∀ z ∈ s, T (X z) = Y z)
    {z : E} (hz : z ∈ s) {A B : E →L[ℝ] E}
    (hA : HasFDerivWithinAt X A s z) (hB : HasFDerivWithinAt Y B s z) (detA : A.det ≠ 0) :
    HasFDerivWithinAt T
      (B.comp ((A.toContinuousLinearEquivOfDetNeZero detA).symm : E →L[ℝ] E))
      (X '' s) (X z) := by
  let g := Function.invFunOn X s
  have lz : g (X z) = z := hI.leftInvOn_invFunOn hz
  have zIm : X z ∈ X '' s := mem_image_of_mem _ hz
  have gm : MapsTo g (X '' s) s := fun _ h ↦ Function.invFunOn_mem h
  have r : RightInvOn g X (X '' s) := fun _ hx ↦ Function.invFunOn_eq hx
  have Hg := (inverse_compact_chart_continuousOn hs hX hI (X z) zIm).tendsto_nhdsWithin gm
  have hA' : HasFDerivWithinAt X
      (A.toContinuousLinearEquivOfDetNeZero detA : E →L[ℝ] E) s (g (X z)) := by
    simpa only [lz,ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hA
  have id' : ∀ᶠ x in 𝓝[X '' s] X z, X (g x) = x :=
    eventually_mem_nhdsWithin.mono (fun _ hx ↦ r hx)
  have Dg := HasFDerivWithinAt.of_local_left_inverse Hg hA' zIm id'
  have d := (show HasFDerivWithinAt Y B s (g (X z)) by rwa [lz]).comp (X z) Dg gm
  have e (x : E) (hx : x ∈ X '' s) : T x = (Y ∘ g) x := by
    rw [Function.comp_apply,← eq (g x) (gm hx),r hx]
  exact d.congr e (e _ zIm)

#print axioms finite_measure_ae_compact_cover
#print axioms inverse_compact_chart_continuousOn
#print axioms transport_derivative_on_inverse_chart
end
end WassersteinHarmonicMapUniqueness
