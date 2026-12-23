import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The quantitative Cauchy–Schwarz bridge from a local L² density to
small-surface-set control.  A second measure may dominate the pole of
interest on the cap, as in boundary change of pole. -/
open Set MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X]

theorem real_L2_norm_sq_eq_integral_memLp {σ : Measure X} {k : X → ℝ}
    (hk : MemLp k 2 σ) : ‖hk.toLp k‖^2 = ∫ x, k x ^ 2 ∂σ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp] with x hx
  change inner ℝ ((hk.toLp k) x) ((hk.toLp k) x) = _
  rw [hx]
  simp [RCLike.inner_apply,pow_two]

theorem cap_integral_le_sqrt_measure {σ : Measure X} [IsFiniteMeasure σ]
    {D J : Set X} (Jm : MeasurableSet J) (JD : J ⊆ D) {k : X → ℝ}
    (hk : MemLp k 2 (σ.restrict D)) :
    (∫ x in J, k x ∂σ) ≤ Real.sqrt (σ.real J) * ‖hk.toLp k‖ := by
  let ν := σ.restrict D
  have ne : ν J ≠ ⊤ := measure_ne_top _ _
  have req : ν.restrict J = σ.restrict J := Measure.restrict_restrict_of_subset JD
  have mreq : ν.real J = σ.real J := by
    rw [Measure.real,Measure.real,Measure.restrict_apply Jm,inter_eq_left.mpr JD]
  let v : Lp ℝ 2 ν := indicatorConstLp 2 Jm ne 1
  let u : Lp ℝ 2 ν := hk.toLp k
  have ve : ‖v‖ = Real.sqrt (σ.real J) := by
    change ‖indicatorConstLp 2 Jm ne (1:ℝ)‖ = _
    rw [norm_indicatorConstLp (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
      mreq,Real.sqrt_eq_rpow]
    norm_num
  have ue : ∀ᵐ x ∂ν.restrict J, u x = k x :=
    ae_mono Measure.restrict_le_self hk.coeFn_toLp
  have e : inner ℝ v u = ∫ x in J, k x ∂σ := by
    change inner ℝ (indicatorConstLp 2 Jm ne (1:ℝ)) u = _
    rw [L2.inner_indicatorConstLp_one]
    exact (integral_congr_ae ue).trans (by rw [req])
  rw [← e,← ve]
  exact real_inner_le_norm _ _

theorem cap_power_control_of_local_L2_domination {σ μ : Measure X}
    [IsFiniteMeasure σ] {D : Set X} (D0 : 0 < σ.real D) {k : X → ℝ}
    (hk : MemLp k 2 (σ.restrict D)) {H B : ℝ} (H0 : 0 ≤ H)
    (bound : ‖hk.toLp k‖ * Real.sqrt (σ.real D) ≤ B)
    (dom : ∀ J, MeasurableSet J → J ⊆ D → μ.real J ≤ H*(∫ x in J, k x ∂σ)) :
    ∀ J, MeasurableSet J → J ⊆ D →
      μ.real J ≤ (H*B)*(σ.real J/σ.real D)^(1/2:ℝ) := by
  intro J Jm JD
  have sqD : 0 < Real.sqrt (σ.real D) := Real.sqrt_pos.2 D0
  have lB : ‖hk.toLp k‖ ≤ B/Real.sqrt (σ.real D) := (le_div_iff₀ sqD).2 bound
  have I := cap_integral_le_sqrt_measure Jm JD hk
  have H' := mul_le_mul_of_nonneg_left I H0
  have HL := mul_le_mul_of_nonneg_left lB (Real.sqrt_nonneg (σ.real J))
  calc
    _ ≤ H * (∫ x in J, k x ∂σ) := dom J Jm JD
    _ ≤ H * (Real.sqrt (σ.real J) * ‖hk.toLp k‖) := H'
    _ ≤ H * (Real.sqrt (σ.real J) * (B/Real.sqrt (σ.real D))) :=
      mul_le_mul_of_nonneg_left HL H0
    _ = _ := by
      rw [← Real.sqrt_eq_rpow,Real.sqrt_div (measureReal_nonneg (μ:=σ))]
      ring

theorem normalized_L2_bound_of_square_bound {σ : Measure X} [IsFiniteMeasure σ]
    {D : Set X} {k : X → ℝ} (hk : MemLp k 2 (σ.restrict D))
    {B : ℝ} (B0 : 0 ≤ B)
    (h : ‖hk.toLp k‖^2 * σ.real D ≤ B^2) :
    ‖hk.toLp k‖ * Real.sqrt (σ.real D) ≤ B := by
  have e : (‖hk.toLp k‖ * Real.sqrt (σ.real D))^2 ≤ B^2 := by
    rw [mul_pow,Real.sq_sqrt measureReal_nonneg]
    exact h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) B0 e

theorem cap_power_control_of_change_of_pole_reverse_holder {σ μ ν : Measure X}
    [IsFiniteMeasure σ] {D : Set X} (D0 : 0 < σ.real D) (νD : 0 < ν.real D)
    {k : X → ℝ} (hk : MemLp k 2 (σ.restrict D))
    {H B : ℝ} (H0 : 0 ≤ H)
    (rh : ‖hk.toLp k‖ * Real.sqrt (σ.real D) ≤ B*ν.real D)
    (rep : ∀ J, MeasurableSet J → J ⊆ D → ν.real J = ∫ x in J, k x ∂σ)
    (cmp : ∀ J, MeasurableSet J → J ⊆ D → μ.real J ≤ H*(ν.real J/ν.real D)) :
    ∀ J, MeasurableSet J → J ⊆ D →
      μ.real J ≤ (H*B)*(σ.real J/σ.real D)^(1/2:ℝ) := by
  have dom : ∀ J, MeasurableSet J → J ⊆ D →
      μ.real J ≤ (H/ν.real D)*(∫ x in J, k x ∂σ) := by
    intro J Jm JD
    calc
      _ ≤ H*(ν.real J/ν.real D) := cmp J Jm JD
      _ = _ := by rw [rep J Jm JD]; ring
  have h := cap_power_control_of_local_L2_domination D0 hk (div_nonneg H0 νD.le) rh dom
  intro J Jm JD
  convert h J Jm JD using 1
  field_simp [νD.ne'] <;> ring
  
theorem finite_measure_ac_of_local_sqrt_density {σ μ : Measure X} [IsFiniteMeasure μ]
    {Y : Set X} (Ym : MeasurableSet Y) (hY : μ Yᶜ = 0)
    {ι : Type*} [Countable ι] (D : ι → Set X)
    (Dm : ∀ i, MeasurableSet (D i)) (cover : Y ⊆ ⋃ i, D i)
    (estimate : ∀ i, ∃ C : ℝ, ∀ J, MeasurableSet J → J ⊆ D i →
      μ.real J ≤ C * Real.sqrt (σ.real J)) :
    μ ≪ σ := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro N Nm N0
  have Z (i : ι) : μ (N ∩ D i) = 0 := by
    obtain ⟨C,hC⟩ := estimate i
    have null : σ (N ∩ D i) = 0 :=
      measure_mono_null inter_subset_left N0
    have bound := hC (N ∩ D i) (Nm.inter (Dm i)) inter_subset_right
    have r0 : μ.real (N ∩ D i) = 0 := by
      have sz : σ.real (N ∩ D i) = 0 := by rw [Measure.real,null,ENNReal.toReal_zero]
      rw [sz,Real.sqrt_zero,mul_zero] at bound
      exact le_antisymm bound measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp r0).resolve_right (measure_ne_top _ _)
  have cov : N ⊆ Yᶜ ∪ ⋃ i, N ∩ D i := by
    intro x hx
    by_cases hy : x ∈ Y
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hy)
      exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
    · exact Or.inl hy
  exact measure_mono_null cov (measure_union_null hY (measure_iUnion_null Z))

#print axioms real_L2_norm_sq_eq_integral_memLp
#print axioms cap_integral_le_sqrt_measure
#print axioms cap_power_control_of_local_L2_domination
#print axioms normalized_L2_bound_of_square_bound
#print axioms cap_power_control_of_change_of_pole_reverse_holder
#print axioms finite_measure_ac_of_local_sqrt_density
end
end WassersteinHarmonicMapUniqueness
