import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-! Construct the actual smooth compact cutoff equal to one on a
prescribed compact set inside the open source. -/
open Set Filter Metric
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem compact_exists_smooth_plateau {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKO : K ⊆ Ω) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x ∈ K, f x = 1 := by
  by_cases hE : K = ∅
  · have Z : tsupport (fun _ : E ↦ (0:ℝ)) = ∅ := by
      change closure (Function.support (0 : E → ℝ)) = ∅
      rw [Function.support_zero,closure_empty]
    refine ⟨fun _ ↦ 0,contDiff_const,?_,?_,fun _ ↦ ⟨le_rfl,zero_le_one⟩,by simp [hE]⟩
    · change IsCompact (tsupport (fun _ : E ↦ (0:ℝ)))
      rw [Z]
      exact isCompact_empty
    · rw [Z]
      exact empty_subset _
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_cthickening_subset_open hΩ hKO
  let U := thickening δ K
  have hU : IsOpen U := isOpen_thickening
  have inc : closure U ⊆ cthickening δ K := closure_thickening_subset_cthickening _ _
  obtain ⟨g,gs,hg,gr⟩ := hU.exists_smooth_support_eq
  have gsub : tsupport g ⊆ cthickening δ K := by
    unfold tsupport
    rw [gs]
    exact inc
  have gsupp : tsupport g ⊆ Ω := gsub.trans hsub
  have gc : HasCompactSupport g :=
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _) gsub
  obtain ⟨m,hm,hmin⟩ := hK.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hE) hg.continuous.continuousOn
  have hpos : 0 < g m := by
    have H : g m ≠ 0 := by
      change m ∈ Function.support g
      rw [gs]
      exact self_subset_thickening hδ K hm
    exact lt_of_le_of_ne (gr (mem_range_self m)).1 H.symm
  let f (x : E) := Real.smoothTransition (g x/g m)
  have hs : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (hg.div_const _)
  have T : tsupport f ⊆ tsupport g := by
    apply closure_mono
    intro x hx h
    exact hx (by simp [f,show g x=0 from h,Real.smoothTransition.zero])
  refine ⟨f,hs,gc.isCompact.of_isClosed_subset (isClosed_tsupport _) T,T.trans gsupp,
    fun x ↦ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_⟩
  intro x hx
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hpos).mpr (by simpa using hmin hx))

#print axioms compact_exists_smooth_plateau
end
end WassersteinHarmonicMapUniqueness
