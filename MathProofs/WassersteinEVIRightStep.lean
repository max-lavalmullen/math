import MathProofs.WassersteinEVIDiscreteWindow
import MathProofs.WassersteinEVIMovementCurve
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Represent exact discrete EVI windows as interval integrals of the
right-step interpolation, not informal Riemann sums. -/
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MetricSpace X]

def resolventRightStep (h : ℝ) (x : ℕ → X) (t : ℝ) : X := x ⌈t/h⌉₊

theorem resolvent_right_grid_bounds {h t : ℝ} (hp : 0 < h) (ht : 0 ≤ t) :
    t ≤ (⌈t/h⌉₊:ℝ)*h ∧ (⌈t/h⌉₊:ℝ)*h < t+h := by
  have A := Nat.le_ceil (t/h)
  have B := Nat.ceil_lt_add_one (div_nonneg ht hp.le)
  refine ⟨(div_le_iff₀ hp).mp A,?_⟩
  have bh := mul_lt_mul_of_pos_right B hp
  rwa [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at bh

theorem resolvent_right_grid_tendsto {h : ℕ → ℝ} (hp : ∀ n, 0 < h n)
    (hl : Tendsto h atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ (⌈t/h n⌉₊:ℝ)*h n) atTop (𝓝 t) := by
  have U : Tendsto (fun n ↦ t+h n) atTop (𝓝 t) := by
    simpa only [add_zero] using tendsto_const_nhds.add hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds U
    (fun n ↦ (resolvent_right_grid_bounds (hp n) ht).1)
    (fun n ↦ (resolvent_right_grid_bounds (hp n) ht).2.le)

theorem resolvent_rightStep_tendsto_of_movement_limit
    {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (x : ℕ → ℕ → X) (t : Set.Ici (0:ℝ)) (w : X)
    (lim : ∀ I : ℕ → ℕ, Tendsto (fun n ↦ (I n:ℝ)*h n) atTop (𝓝 (t:ℝ)) →
      Tendsto (fun n ↦ x n (I n)) atTop (𝓝 w)) :
    Tendsto (fun n ↦ resolventRightStep (h n) (x n) t) atTop (𝓝 w) :=
  lim (fun n ↦ ⌈(t:ℝ)/h n⌉₊) (resolvent_right_grid_tendsto hp hl t.property)

theorem resolvent_rightStep_on_cell {h : ℝ} (hp : 0 < h) (x : ℕ → X) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ioc ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h)) :
    resolventRightStep h x t = x (k+1) := by
  have K : ⌈t/h⌉₊ = k+1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
    ⟨by simpa only [Nat.add_sub_cancel] using (lt_div_iff₀ hp).mpr ht.1,
      (div_le_iff₀ hp).mpr ht.2⟩
  rw [resolventRightStep,K]

theorem measurable_resolventRightStep_observable (h : ℝ) (x : ℕ → X) (E : X → ℝ) :
    Measurable (fun t ↦ E (resolventRightStep h x t)) :=
  (measurable_of_countable (f:=E ∘ x)).comp (Nat.measurable_ceil.comp (measurable_id.div_const h))

theorem intervalIntegrable_resolventRightStep_observable {E : X → ℝ} {C : ℝ}
    (B : ∀ u, |E u| ≤ C) (h : ℝ) (x : ℕ → X) (r s : ℝ) :
    IntervalIntegrable (fun t ↦ E (resolventRightStep h x t)) volume r s := by
  rw [intervalIntegrable_iff]
  letI : IsFiniteMeasure (volume.restrict (uIoc r s)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    simp [uIoc,Real.volume_Ioc]⟩
  apply Integrable.of_bound (measurable_resolventRightStep_observable h x E).aestronglyMeasurable C
  exact ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs] using B (resolventRightStep h x t)

theorem resolvent_rightStep_cell_integral (h : ℝ) (hp : 0 < h) (x : ℕ → X) (E : X → ℝ) (k : ℕ) :
    (∫ t in (k:ℝ)*h..((k+1:ℕ):ℝ)*h, E (resolventRightStep h x t)) = h * E (x (k+1)) := by
  have le : (k:ℝ)*h ≤ ((k+1:ℕ):ℝ)*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hp.le
  rw [intervalIntegral.integral_of_le le,
    setIntegral_congr_fun measurableSet_Ioc (show EqOn (fun t ↦ E (resolventRightStep h x t))
      (fun _ ↦ E (x (k+1))) (Ioc ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h)) from
        fun t ht ↦ congrArg E (resolvent_rightStep_on_cell hp x k ht)),
    setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr le)]
  push_cast
  ring

theorem resolvent_rightStep_window_integral {E : X → ℝ} {C : ℝ}
    (B : ∀ u, |E u| ≤ C) {h : ℝ} (hp : 0 < h) (x : ℕ → X) (m n : ℕ) :
    (∫ t in (m:ℝ)*h..((m+n:ℕ):ℝ)*h, E (resolventRightStep h x t)) =
      h*(∑ k ∈ Finset.range n,E (x (m+k+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih,← resolvent_rightStep_cell_integral h hp x E (m+n)]
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_resolventRightStep_observable B h x _ _)
      (intervalIntegrable_resolventRightStep_observable B h x _ _)

theorem entropy_resolvent_rightStep_window_evi {E : X → ℝ}
    (gc : HasCommonBaseSquaredConvexity E) {h : ℝ} (hp : 0 < h)
    (x : ℕ → X) (step : ∀ i, IsEntropyResolvent E h (x i) (x (i+1)))
    (y : X) {C : ℝ} (B : ∀ u, |E u-E y| ≤ C) (m n : ℕ) :
    dist (x (m+n)) y ^ 2 / 2 +
      (∫ t in (m:ℝ)*h..((m+n:ℕ):ℝ)*h, E (resolventRightStep h x t)-E y) ≤
      dist (x m) y ^ 2 / 2 := by
  rw [resolvent_rightStep_window_integral (E:=fun u ↦ E u-E y) B hp x m n]
  have L := entropy_resolvent_window_evi gc hp x step y m n
  have P : 0 ≤ ∑ k ∈ Finset.range n, dist (x (m+k)) (x (m+k+1))^2 / 2 :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (by norm_num)
  linarith only [L,P]

#print axioms resolvent_right_grid_bounds
#print axioms resolvent_right_grid_tendsto
#print axioms resolvent_rightStep_tendsto_of_movement_limit
#print axioms measurable_resolventRightStep_observable
#print axioms intervalIntegrable_resolventRightStep_observable
#print axioms resolvent_rightStep_window_integral
#print axioms entropy_resolvent_rightStep_window_evi
end
end WassersteinHarmonicMapUniqueness
