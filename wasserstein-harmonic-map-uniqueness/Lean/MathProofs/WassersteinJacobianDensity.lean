import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Precise change of density on an injective differentiability chart.
The coordinate maps need not be differentiable on an open neighborhood. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m μ : Measure E} [IsAddHaarMeasure m] [IsFiniteMeasure μ]
  {s : Set E} {F : E → E} {D : E → E →L[ℝ] E}

omit [IsFiniteMeasure μ] in
theorem jacobian_chart_push_ac (hs : MeasurableSet s)
    (hD : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hI : InjOn F s) (hF : Measurable F)
    (hμ : μ ≪ m) (hJ : ∀ᵐ x ∂(μ.restrict s), (D x).det ≠ 0) :
    (μ.restrict s).map F ≪ m := by
  refine AbsolutelyContinuous.mk ?_
  intro t ht hzero
  rw [Measure.map_apply hF ht, Measure.restrict_apply (hF ht)]
  let u := F ⁻¹' t ∩ s
  have hu : MeasurableSet u := (hF ht).inter hs
  have im0 : m (F '' u) = 0 := measure_mono_null
    (by rintro y ⟨x,hx,rfl⟩; exact hx.1) hzero
  have A := lintegral_abs_det_fderiv_eq_addHaar_image m hu
    (fun x hx ↦ (hD x hx.2).mono inter_subset_right) (hI.mono inter_subset_right)
  rw [im0] at A
  have mJ := aemeasurable_ofReal_abs_det_fderivWithin m hu
    (fun x hx ↦ (hD x hx.2).mono inter_subset_right)
  have j0 := (lintegral_eq_zero_iff' mJ).mp A
  have nz : ∀ᵐ x ∂(μ.restrict u), (D x).det ≠ 0 :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl)).ae_le hJ
  have j0' := (hμ.restrict u).ae_le j0
  have bot : ∀ᵐ x ∂(μ.restrict u), False := by
    filter_upwards [j0',nz] with x hz hx
    exact hx (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (abs_nonneg _)))
  simpa [ae_iff, ← Measure.restrict_apply MeasurableSet.univ] using bot

theorem jacobian_chart_pull_density (hs : MeasurableSet s)
    (hD : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hI : InjOn F s) (hF : Measurable F)
    (hμ : μ ≪ m) {ν : Measure E} [IsFiniteMeasure ν] (hν : ν ≪ m)
    (hmap : (μ.restrict s).map F = ν.restrict (F '' s)) :
    ∀ᵐ x ∂(m.restrict s),
      ν.rnDeriv m (F x) * ENNReal.ofReal |(D x).det| = μ.rnDeriv m x := by
  let j (x : E) := ENNReal.ofReal |(D x).det|
  let f (x : E) := ν.rnDeriv m (F x) * j x
  let g := μ.rnDeriv m
  have mf : AEMeasurable f (m.restrict s) :=
    ((Measure.measurable_rnDeriv ν m).comp hF).aemeasurable.mul
      (aemeasurable_ofReal_abs_det_fderivWithin m hs hD)
  have mg : Measurable g := Measure.measurable_rnDeriv _ _
  have Eq : (m.restrict s).withDensity f = μ.restrict s := by
    ext t ht
    let u := t ∩ s
    have hu : MeasurableSet u := ht.inter hs
    have huS : u ⊆ s := inter_subset_right
    have hDu : ∀ x ∈ u, HasFDerivWithinAt F (D x) u x :=
      fun x hx ↦ (hD x hx.2).mono huS
    have hFu := measurable_image_of_fderivWithin hu hDu (hI.mono huS)
    have pre : F ⁻¹' (F '' u) ∩ s = u := by
      ext x; constructor
      · rintro ⟨⟨y, hy, e⟩,hx⟩
        exact hI (huS hy) hx e ▸ hy
      · intro hx
        exact ⟨mem_image_of_mem _ hx,huS hx⟩
    calc
      ((m.restrict s).withDensity f) t = ∫⁻ x in u, f x ∂m := by
        rw [withDensity_apply _ ht,Measure.restrict_restrict ht]
      _ = ∫⁻ x in F '' u, ν.rnDeriv m x ∂m := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m hu hDu (hI.mono huS)]
        simp only [f,j,mul_comm]
      _ = ν (F '' u) := by
        rw [← withDensity_apply _ hFu, Measure.withDensity_rnDeriv_eq _ _ hν]
      _ = (ν.restrict (F '' s)) (F '' u) := by
        rw [Measure.restrict_apply hFu,inter_eq_left.mpr (image_mono huS)]
      _ = (μ.restrict s) t := by
        rw [← hmap, Measure.map_apply hF hFu,
          Measure.restrict_apply (hF hFu), pre, Measure.restrict_apply ht]
  have Eq' : (m.restrict s).withDensity f = (m.restrict s).withDensity g := by
    rw [Eq,← restrict_withDensity hs,Measure.withDensity_rnDeriv_eq _ _ hμ]
  haveI : IsFiniteMeasure ((m.restrict s).withDensity f) := Eq ▸ inferInstance
  haveI : IsFiniteMeasure ((m.restrict s).withDensity g) := Eq' ▸ inferInstance
  have ae := (Measure.rnDeriv_withDensity (m.restrict s) mf.measurable_mk).trans mf.ae_eq_mk.symm
  rw [← withDensity_congr_ae mf.ae_eq_mk, Eq'] at ae
  exact ae.symm.trans (Measure.rnDeriv_withDensity _ mg)

/-- The exceptional points where no usable inverse differential exists have
zero weight under any law whose projected marginal is absolutely continuous. -/
theorem jacobian_chart_det_ne_zero_of_push_ac
    {ρ : Measure E} (hF : Measurable F)
    (hD : ∀ x ∈ s, HasFDerivWithinAt F (D x) s x)
    (hρ : ∀ᵐ x ∂ρ, x ∈ s) (hν : ρ.map F ≪ m) :
    ∀ᵐ x ∂ρ, (D x).det ≠ 0 := by
  let bad := {x | x ∈ s ∧ (D x).det = 0}
  have v0 : m (F '' bad) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero m
      (fun x hx ↦ (hD x hx.1).mono (fun _ hy ↦ hy.1)) (fun _ hx ↦ hx.2)
  obtain ⟨N,hN,mN,zN⟩ := exists_measurable_superset_of_null v0
  have z : ρ (F ⁻¹' N) = 0 := (Measure.map_apply hF mN).symm.trans (hν zN)
  have ae : ∀ᵐ x ∂ρ, x ∉ F ⁻¹' N := by simpa [ae_iff] using z
  filter_upwards [ae,hρ] with x hx xs hx0
  exact hx (hN ⟨x,⟨xs,hx0⟩,rfl⟩)

/-- Countably many possibly overlapping charts suffice. Because the map
is injective on their union, there is no multiplicity factor. -/
theorem jacobian_countable_chart_density {ι : Type*} [Countable ι]
    (S : ι → Set E) (hS : ∀ i, MeasurableSet (S i))
    (hcover : ∀ᵐ x ∂μ, x ∈ ⋃ i, S i)
    (hI : InjOn F (⋃ i, S i)) (hF : Measurable F) (hμ : μ ≪ m)
    (hD : ∀ i, ∀ x ∈ S i, HasFDerivWithinAt F (D x) (S i) x)
    (hJ : ∀ᵐ x ∂μ, (D x).det ≠ 0) :
    μ.map F ≪ m ∧
    ∀ᵐ x ∂μ, (μ.map F).rnDeriv m (F x) * ENNReal.ofReal |(D x).det| = μ.rnDeriv m x := by
  let ν := μ.map F
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ F
  have restr : μ.restrict (⋃ i, S i) = μ := restrict_eq_self_of_ae_mem hcover
  have SI (i : ι) : S i ⊆ ⋃ i, S i := subset_iUnion S i
  have ac (i : ι) : (μ.restrict (S i)).map F ≪ m :=
    jacobian_chart_push_ac (m:=m) (hS i) (hD i) (hI.mono (SI i)) hF hμ
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hJ)
  have hν : ν ≪ m := by
    refine AbsolutelyContinuous.mk ?_
    intro t ht hz
    have h0 (i : ι) : μ (F ⁻¹' t ∩ S i) = 0 := by
      simpa only [Measure.map_apply hF ht,Measure.restrict_apply (hF ht)] using ac i hz
    have B : μ (⋃ i, F ⁻¹' t ∩ S i) = 0 := measure_iUnion_null h0
    rw [← inter_iUnion, ← Measure.restrict_apply (hF ht), restr] at B
    simpa only [ν,Measure.map_apply hF ht] using B
  refine ⟨hν,?_⟩
  suffices H : ∀ᵐ x ∂μ.restrict (⋃ i, S i),
      ν.rnDeriv m (F x) * ENNReal.ofReal |(D x).det| = μ.rnDeriv m x by
    simpa only [restr] using H
  refine (ae_restrict_iUnion_iff S _).2 ?_
  intro i
  have hi := hI.mono (SI i)
  have mi := measurable_image_of_fderivWithin (hS i) (hD i) hi
  have im : F ⁻¹' (F '' S i) ∩ (⋃ j, S j) = S i := by
    ext x; constructor
    · rintro ⟨⟨y,hy,e⟩,hx⟩
      exact hI (SI i hy) hx e ▸ hy
    · intro hx
      exact ⟨mem_image_of_mem F hx,SI i hx⟩
  have eq : (μ.restrict (S i)).map F = ν.restrict (F '' S i) := by
    ext t ht
    rw [Measure.map_apply hF ht,Measure.restrict_apply (hF ht),
      Measure.restrict_apply ht,show ν = μ.map F from rfl,
      Measure.map_apply hF (ht.inter mi),preimage_inter]
    conv_rhs => rw [← restr,Measure.restrict_apply ((hF ht).inter (hF mi)),inter_assoc,im]
  exact (hμ.restrict (S i)).ae_le
    (jacobian_chart_pull_density (hS i) (hD i) hi hF hμ hν eq)

#print axioms jacobian_chart_det_ne_zero_of_push_ac
#print axioms jacobian_countable_chart_density
#print axioms jacobian_chart_push_ac
#print axioms jacobian_chart_pull_density
end
end WassersteinHarmonicMapUniqueness
