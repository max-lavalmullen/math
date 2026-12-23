import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Match the common mass of each continuity cell and put only the
remaining marginals into the residual coupling. This is an actual
coupling, including empty cells and the zero residual case. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1400000
variable {X J : Type*} [MeasurableSpace X] [Nonempty X] [Fintype J]

theorem finite_measure_univ_smul_normalize (μ : FiniteMeasure X) :
    (μ : Measure X) = (μ : Measure X) univ • (μ.normalize : Measure X) := by
  have h := congrArg (fun u : FiniteMeasure X ↦ (u : Measure X)) μ.self_eq_mass_smul_normalize
  change (μ : Measure X) = (μ.mass : ℝ≥0∞) • (μ.normalize : Measure X) at h
  simpa only [FiniteMeasure.ennreal_mass] using h

theorem finite_measure_normalize_ae_restrict (μ : Measure X) [IsFiniteMeasure μ]
    {C : Set X} (hC : MeasurableSet C) (hpos : μ C ≠ 0) :
    ∀ᵐ x ∂(FiniteMeasure.normalize (⟨μ.restrict C,inferInstance⟩ : FiniteMeasure X) : Measure X), x ∈ C := by
  let A : FiniteMeasure X := ⟨μ.restrict C,inferInstance⟩
  have na : A ≠ 0 := by
    intro ex
    have h := congrArg (fun x : FiniteMeasure X ↦ (x : Measure X) univ) ex
    change μ.restrict C univ = 0 at h
    exact hpos (by simpa only [Measure.restrict_apply_univ] using h)
  change ∀ᵐ x ∂(A.normalize : Measure X), x ∈ C
  rw [A.toMeasure_normalize_eq_of_nonzero na]
  exact Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hC)

theorem measure_map_fintype_sum {Y : Type*} [MeasurableSpace Y] (f : X → Y)
    (hf : Measurable f) (a : J → Measure X) :
    Measure.map f (∑ j, a j) = ∑ j, (a j).map f := by
  ext S hS
  rw [Measure.map_apply hf hS,Measure.finset_sum_apply,Measure.finset_sum_apply]
  simp_rw [Measure.map_apply hf hS]

theorem matched_partition_coupling
    (a b : ProbabilityMeasure X) (C : J → Set X)
    (cover : ⋃ j, C j = univ) (disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (mc : ∀ j, MeasurableSet (C j))
    (cost : X × X → ℝ≥0∞) (small big : ℝ≥0∞)
    (sc : ∀ j, ∀ x ∈ C j, ∀ y ∈ C j, cost (x,y) ≤ small)
    (bc : ∀ z, cost z ≤ big) :
    ∃ π : Measure (X × X), π.map Prod.fst = (a : Measure X) ∧ π.map Prod.snd = (b : Measure X) ∧
      (∫⁻ z, cost z ∂π) ≤ small + big*(1 - ∑ j, min ((a : Measure X) (C j)) ((b : Measure X) (C j))) := by
  classical
  let u (j : J) := (a : Measure X) (C j)
  let v (j : J) := (b : Measure X) (C j)
  let w (j : J) := min (u j) (v j)
  let A (j : J) : FiniteMeasure X := ⟨(a : Measure X).restrict (C j),inferInstance⟩
  let B (j : J) : FiniteMeasure X := ⟨(b : Measure X).restrict (C j),inferInstance⟩
  let α (j : J) : Measure X := (A j).normalize
  let β (j : J) : Measure X := (B j).normalize
  letI ia (j : J) : IsProbabilityMeasure (α j) := (A j).normalize.property
  letI ib (j : J) : IsProbabilityMeasure (β j) := (B j).normalize.property
  have dec (m : ProbabilityMeasure X) :
      (∑ j, (m : Measure X).restrict (C j)) = (m : Measure X) := by
    rw [← Measure.sum_fintype,← Measure.restrict_iUnion disj mc,cover,Measure.restrict_univ]
  have U (j : J) : u j • α j = (a : Measure X).restrict (C j) := by
    have h := (finite_measure_univ_smul_normalize (A j)).symm
    change (((a : Measure X).restrict (C j)) univ) • α j = (a : Measure X).restrict (C j) at h
    rw [Measure.restrict_apply_univ] at h
    exact h
  have V (j : J) : v j • β j = (b : Measure X).restrict (C j) := by
    have h := (finite_measure_univ_smul_normalize (B j)).symm
    change (((b : Measure X).restrict (C j)) univ) • β j = (b : Measure X).restrict (C j) at h
    rw [Measure.restrict_apply_univ] at h
    exact h
  have msum (m : ProbabilityMeasure X) : (∑ j, (m : Measure X) (C j)) = 1 := by
    have h := congrArg (fun l : Measure X ↦ l univ) (dec m)
    simpa only [Measure.finset_sum_apply,Measure.restrict_apply_univ,measure_univ] using h
  have su : ∑ j, u j = 1 := msum a
  have sv : ∑ j, v j = 1 := msum b
  have ws : ∑ j, w j ≤ 1 := (Finset.sum_le_sum (fun j _ ↦ min_le_left (u j) (v j))).trans_eq su
  let r : ℝ≥0∞ := 1 - ∑ j, w j
  let am : Measure X := ∑ j, (u j-w j) • α j
  let bm : Measure X := ∑ j, (v j-w j) • β j
  have mass (p : J → ℝ≥0∞) (h : ∀ j, w j ≤ p j) (hp : ∑ j, p j = 1) :
      (∑ j, (p j-w j)) = r := by
    apply ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top
    rw [← Finset.sum_add_distrib]
    simp_rw [tsub_add_cancel_of_le (h _)]
    exact hp
  have amr : am univ = r := by
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact mass u (fun j ↦ min_le_left ..) su
  have bmr : bm univ = r := by
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact mass v (fun j ↦ min_le_right ..) sv
  have rn : r < ⊤ := tsub_le_self.trans_lt ENNReal.one_lt_top
  let amf : FiniteMeasure X := ⟨am,⟨amr ▸ rn⟩⟩
  let bmf : FiniteMeasure X := ⟨bm,⟨bmr ▸ rn⟩⟩
  let γ : Measure (X × X) := ∑ j, w j • (α j).prod (β j)
  let Δ : Measure (X × X) := r • (amf.normalize : Measure X).prod (bmf.normalize : Measure X)
  have amm : r • (amf.normalize : Measure X) = am := by
    rw [← amr]
    exact (finite_measure_univ_smul_normalize amf).symm
  have bmm : r • (bmf.normalize : Measure X) = bm := by
    rw [← bmr]
    exact (finite_measure_univ_smul_normalize bmf).symm
  refine ⟨γ+Δ,?_,?_,?_⟩
  · rw [Measure.map_add _ _ measurable_fst]
    change (Measure.map Prod.fst (∑ j, w j • (α j).prod (β j))) + Measure.map Prod.fst Δ = _
    rw [measure_map_fintype_sum _ measurable_fst]
    simp only [Δ,Measure.map_smul,Measure.map_fst_prod,measure_univ,one_smul,amm]
    change (∑ j, w j • α j) + ∑ j, (u j-w j) • α j = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j, (a : Measure X).restrict (C j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← add_smul,add_comm (w j),tsub_add_cancel_of_le
          (show w j ≤ u j from min_le_left ..),U]
      _ = _ := dec a
  · rw [Measure.map_add _ _ measurable_snd]
    change (Measure.map Prod.snd (∑ j, w j • (α j).prod (β j))) + Measure.map Prod.snd Δ = _
    rw [measure_map_fintype_sum _ measurable_snd]
    simp only [Δ,Measure.map_smul,Measure.map_snd_prod,measure_univ,one_smul,bmm]
    change (∑ j, w j • β j) + ∑ j, (v j-w j) • β j = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j, (b : Measure X).restrict (C j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← add_smul,add_comm (w j),tsub_add_cancel_of_le
          (show w j ≤ v j from min_le_right ..),V]
      _ = _ := dec b
  · have G : ∀ j, (∫⁻ z, cost z ∂(w j • (α j).prod (β j))) ≤ w j*small := by
      intro j
      rw [lintegral_smul_measure]
      by_cases h : w j = 0
      · simp only [h,zero_smul,zero_mul,le_refl]
      · have un : u j ≠ 0 := fun hu ↦ h (by simp [w,hu])
        have vn : v j ≠ 0 := fun hv ↦ h (by simp [w,hv])
        have xae := finite_measure_normalize_ae_restrict (a : Measure X) (mc j) un
        have yae := finite_measure_normalize_ae_restrict (b : Measure X) (mc j) vn
        have aeP : ∀ᵐ z ∂(α j).prod (β j), z.1 ∈ C j ∧ z.2 ∈ C j := by
          apply (ae_prod_mem_iff_ae_ae_mem ((mc j).prod (mc j))).2
          exact xae.mono (fun x hx ↦ yae.mono (fun y hy ↦ ⟨hx,hy⟩))
        change w j * (∫⁻ z, cost z ∂(α j).prod (β j)) ≤ _
        refine mul_le_mul_left' ?_ _
        calc
          _ ≤ ∫⁻ _ : X × X, small ∂(α j).prod (β j) :=
            lintegral_mono_ae (aeP.mono (fun z hz ↦ sc j z.1 hz.1 z.2 hz.2))
          _ = small := by simp
    have hG : (∫⁻ z, cost z ∂γ) ≤ small := by
      rw [lintegral_finset_sum_measure]
      calc
        _ ≤ ∑ j, w j * small := Finset.sum_le_sum (fun j _ ↦ G j)
        _ ≤ small := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left' ws
    have hΔ : (∫⁻ z, cost z ∂Δ) ≤ big * r := by
      calc
        _ ≤ ∫⁻ _ : X × X, big ∂Δ := lintegral_mono bc
        _ = big*r := by simp [Δ,smul_eq_mul]
    rw [lintegral_add_measure]
    exact add_le_add hG hΔ

#print axioms finite_measure_univ_smul_normalize
#print axioms finite_measure_normalize_ae_restrict
#print axioms matched_partition_coupling
end
end WassersteinHarmonicMapUniqueness
