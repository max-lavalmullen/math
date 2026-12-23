import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp

/-! Formalization of the calibration and common-tie components. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace ExpectedDemand

theorem mixture_quantile_bracket (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    ∃ q : ℝ, (μ.real (Iio q) ≤ r ∧ r ≤ μ.real (Iic q)) ∧
      (μ.real (Iio 0) = 0 → 0 ≤ q) := by
  let S : Set ℝ := {x | r ≤ cdf μ x}
  have h₁ : ∀ᶠ x : ℝ in atTop, r < cdf μ x :=
    (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hr')
  obtain ⟨u, hu⟩ := eventually_atTop.1 h₁
  have hs : S.Nonempty := ⟨u, (hu u le_rfl).le⟩
  have h₀ : ∀ᶠ x : ℝ in atBot, cdf μ x < r :=
    (tendsto_cdf_atBot μ).eventually (gt_mem_nhds hr)
  obtain ⟨l, hl⟩ := eventually_atBot.1 h₀
  have hb : BddBelow S := ⟨l, fun x hx => le_of_not_ge (fun h => (hl x h).not_ge hx)⟩
  let q := sInf S
  have hx_right (x : ℝ) (hx : q < x) : r ≤ cdf μ x := by
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hs hx
    exact (show r ≤ cdf μ y from hy).trans (monotone_cdf μ hyx.le)
  have hx_left (x : ℝ) (hx : x < q) : cdf μ x ≤ r := by
    by_contra! h
    exact (not_le_of_gt hx) (csInf_le hb (show x ∈ S from h.le))
  have hright : r ≤ cdf μ q :=
    ge_of_tendsto ((cdf μ).right_continuous q |>.mono Ioi_subset_Ici_self)
      (eventually_nhdsWithin_of_forall hx_right)
  have hleft : Function.leftLim (cdf μ) q ≤ r :=
    le_of_tendsto ((monotone_cdf μ).tendsto_leftLim q)
      (eventually_nhdsWithin_of_forall hx_left)
  have hleftNonneg : 0 ≤ Function.leftLim (cdf μ) q :=
    ge_of_tendsto' ((monotone_cdf μ).tendsto_leftLim q) (cdf_nonneg μ)
  have h' : μ.real (Iio q) = Function.leftLim (cdf μ) q := by
    conv_lhs => rw [← measure_cdf μ]
    rw [measureReal_def,
      StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot μ), sub_zero,
      ENNReal.toReal_ofReal hleftNonneg]
  refine ⟨q, ⟨by rwa [h'], by rwa [← cdf_eq_real]⟩, ?_⟩
  intro hn
  refine le_csInf hs ?_
  intro x hxs
  by_contra! hx
  have hh : μ.real (Iic x) ≤ μ.real (Iio 0) :=
    measureReal_mono (Iic_subset_Iio.mpr hx)
  rw [← cdf_eq_real, hn] at hh
  exact (not_le_of_gt hr) (hxs.trans hh)

theorem atom_split (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    μ.real (Iic q) = μ.real (Iio q) + μ.real {q} := by
  have hu : Iio q ∪ {q} = Iic q := by
    ext x
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic]
    exact le_iff_lt_or_eq.symm
  have hd : Disjoint (Iio q) ({q} : Set ℝ) := by
    simp
  rw [← hu, measureReal_union hd (measurableSet_singleton q)]

theorem calibrate_mixture_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hn : μ.real (Iio 0) = 0) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∃ q η : ℝ, 0 ≤ q ∧ η ∈ Icc 0 1 ∧ μ.real (Ioi q) + η * μ.real {q} = d := by
  obtain ⟨q, ⟨hl, hh⟩, hq⟩ :=
    mixture_quantile_bracket μ (r := 1-d) (by linarith) (by linarith)
  have hcomp := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := q))
  rw [compl_Iic, measureReal_univ_eq_one] at hcomp
  have hs := atom_split μ q
  have hlo : μ.real (Ioi q) ≤ d := by linarith
  have hhi : d ≤ μ.real (Ioi q) + μ.real {q} := by linarith
  by_cases hm : μ.real {q} = 0
  · refine ⟨q,0,hq hn,⟨le_rfl,zero_le_one⟩,?_⟩
    rw [hm] at hhi
    simp only [zero_mul, add_zero]
    linarith
  · have hm₀ : 0 < μ.real {q} := (measureReal_nonneg (μ := μ)).lt_of_ne (Ne.symm hm)
    refine ⟨q,(d-μ.real (Ioi q))/μ.real {q},hq hn,
      ⟨div_nonneg (sub_nonneg.mpr hlo) hm₀.le, (div_le_one hm₀).2 (by linarith)⟩,?_⟩
    rw [div_mul_cancel₀ _ hm]
    ring

noncomputable def marketMixture {n : ℕ} (μ : Fin n → Measure ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • (∑ i, μ i)

theorem marketMixture_prob {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (marketMixture μ) := by
  constructor
  unfold marketMixture
  rw [Measure.smul_apply, Measure.finset_sum_apply]
  simp [ENNReal.inv_mul_cancel, hn.ne']

theorem marketMixture_real {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (s : Set ℝ) :
    (marketMixture μ).real s = (∑ i, (μ i).real s) / n := by
  unfold marketMixture
  rw [measureReal_def, Measure.smul_apply, Measure.finset_sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ => measure_ne_top (μ i) s)]
  simp only [measureReal_def, div_eq_mul_inv, mul_comm]

/-- Common threshold and tie probability for specified marginals and nonzero expected demand.
The demand one endpoint uses threshold 0 and accepts every nonnegative value. -/
theorem market_calibration {n : ℕ} (hn : 0 < n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, (μ i).real (Iio 0) = 0)
    {s : ℝ} (hsp : 0 < s) (hsn : s ≤ n) :
    ∃ t η : ℝ, 0 ≤ t ∧ η ∈ Icc 0 1 ∧
      ∑ i, ((μ i).real (Ioi t) + η * (μ i).real {t}) = s := by
  classical
  let ν := marketMixture μ
  haveI : IsProbabilityMeasure ν := marketMixture_prob hn μ
  have hν : ν.real (Iio 0) = 0 := by
    change (marketMixture μ).real (Iio 0) = _
    simp [marketMixture_real, hμ]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases he : s = n
  · refine ⟨0, 1, le_rfl, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have h (i : Fin n) : (μ i).real (Ioi 0) + 1 * (μ i).real {0} = 1 := by
      have hc := measureReal_add_measureReal_compl (μ := μ i) (measurableSet_Iic (a := (0:ℝ)))
      rw [compl_Iic, measureReal_univ_eq_one, atom_split, hμ i, zero_add] at hc
      linarith
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, he]
  · obtain ⟨t,η,ht,hη,heq⟩ := calibrate_mixture_tail ν hν (d := s/n)
      (div_pos hsp hn') ((div_lt_one hn').2 (lt_of_le_of_ne hsn he))
    change (marketMixture μ).real (Ioi t) + η * (marketMixture μ).real {t} = _ at heq
    rw [marketMixture_real, marketMixture_real, ← mul_div_assoc, ← add_div] at heq
    have h := (div_left_inj' hn'.ne').1 heq
    refine ⟨t,η,ht,hη,?_⟩
    simpa [Finset.sum_add_distrib,Finset.mul_sum] using h

/-- Qualification probability using a uniform tie coin, expressed solely
through its CDF on the unit interval and independence from the value. -/
theorem qualification_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X U : Ω → ℝ} (hX : Measurable X) (hU : Measurable U)
    (hind : IndepFun X U μ) (t η : ℝ) (hη : μ.real (U ⁻¹' Iic η) = η) :
    μ.real {ω | t < X ω ∨ X ω = t ∧ U ω ≤ η} =
      μ.real (X ⁻¹' Ioi t) + η * μ.real (X ⁻¹' {t}) := by
  have hset : {ω | t < X ω ∨ X ω = t ∧ U ω ≤ η} =
      X ⁻¹' Ioi t ∪ (X ⁻¹' {t} ∩ U ⁻¹' Iic η) := by
    rfl
  have hd : Disjoint (X ⁻¹' Ioi t) (X ⁻¹' {t} ∩ U ⁻¹' Iic η) := by
    refine Set.disjoint_left.2 ?_
    intro ω hgt hEq
    exact (show t < X ω from hgt).ne (show X ω = t from hEq.1).symm
  rw [hset, measureReal_union hd ((hX (measurableSet_singleton t)).inter (hU measurableSet_Iic))]
  simp only [measureReal_def, hind.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton t) measurableSet_Iic, ENNReal.toReal_mul]
  rw [measureReal_def] at hη
  rw [hη,mul_comm η]

#print axioms market_calibration
#print axioms qualification_mass

#print axioms mixture_quantile_bracket
#print axioms calibrate_mixture_tail

end ExpectedDemand
