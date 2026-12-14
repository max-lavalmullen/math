import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact equal-weight finite date averages as integrals of right-endpoint step functions.
The time-zero endpoint is excluded on both sides. -/
open scoped BigOperators Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def meshDate (T : ℕ) (s : ℝ) : ℕ := ⌈(T:ℝ)*s⌉₊

theorem meshDate_mem {T : ℕ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    meshDate T s ∈ Finset.Icc 1 T := by
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  exact Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr (mul_pos hTr hs.1),Nat.ceil_le.mpr (by nlinarith [hs.2])⟩

theorem meshDate_tendsto_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun T : ℕ ↦ meshDate T s) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  have H := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((n:ℝ)/s))
  filter_upwards [H] with T hT
  have h : (n:ℝ) < (T:ℝ)*s := (div_lt_iff₀ hs).mp hT
  exact (Nat.lt_ceil.mpr h).le

theorem meshDate_ratio_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun T : ℕ ↦ (meshDate T s : ℝ)/(T:ℝ)) atTop (𝓝 s) := by
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ), Metric.tendsto_nhds.mp hinv ε hε] with T hT hh
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have hbase : (T:ℝ)*s ≤ (meshDate T s:ℝ) := Nat.le_ceil _
  have hhi : (meshDate T s:ℝ) < (T:ℝ)*s+1 := Nat.ceil_lt_add_one (by positivity)
  have hlow : s ≤ (meshDate T s:ℝ)/(T:ℝ) := (le_div_iff₀ hR).2 (by linarith)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hlow)]
  have hi : (T:ℝ)⁻¹ < ε := by
    rw [Real.dist_eq,sub_zero] at hh
    change |(T:ℝ)⁻¹| < ε at hh
    rw [abs_of_nonneg (inv_nonneg.mpr hR.le)] at hh
    exact hh
  calc
    _ = ((meshDate T s:ℝ)-(T:ℝ)*s)/(T:ℝ) := by
      rw [sub_div]; field_simp
    _ ≤ (T:ℝ)⁻¹ := by rw [← one_div]; exact div_le_div_of_nonneg_right (by linarith) hR.le
    _ < ε := hi

private theorem meshDate_on_cell {T : ℕ} (hT : 0 < T) {j : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ioc ((j:ℝ)/(T:ℝ)) (((j+1:ℕ):ℝ)/(T:ℝ))) :
    meshDate T s = j+1 := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  have h₁ : (j:ℝ) < (T:ℝ)*s := by linarith [(div_lt_iff₀ hR).mp hs.1]
  have h₂ : (T:ℝ)*s ≤ ((j+1:ℕ):ℝ) := by linarith [(le_div_iff₀ hR).mp hs.2]
  exact (Nat.ceil_le.mpr h₂).antisymm (Nat.lt_ceil.mpr h₁)

theorem measurable_meshStep (T : ℕ) (r : ℕ → ℝ) :
    Measurable (fun s ↦ r (meshDate T s)) :=
  (measurable_of_countable r).comp (Nat.measurable_ceil.comp (by fun_prop : Measurable (fun s : ℝ ↦ (T:ℝ)*s)))

/-- Right-endpoint step function has exactly the original date average. -/
theorem meshStep_integral_eq {T : ℕ} (hT : 0 < T) (r : ℕ → ℝ) :
    (∫ s in (0:ℝ)..1, r (meshDate T s)) =
      (∑ t ∈ Finset.Icc 1 T, r t)/(T:ℝ) := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  let a (j : ℕ) := (j:ℝ)/(T:ℝ)
  let f (s : ℝ) := r (meshDate T s)
  have hlen (j : ℕ) : a j ≤ a (j+1) := by dsimp [a]; gcongr; omega
  have hcell (j : ℕ) : ∫ s in a j..a (j+1), f s = r (j+1)/(T:ℝ) := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ r (j+1)) (by
      rw [uIoc_of_le (hlen j)]
      exact Eventually.of_forall fun s hs ↦ congrArg r (meshDate_on_cell hT hs)),
      intervalIntegral.integral_const,smul_eq_mul]
    dsimp [a]
    push_cast
    ring
  have hInt (j : ℕ) : IntervalIntegrable f volume (a j) (a (j+1)) := by
    have hEq : f =ᵐ[volume.restrict (uIoc (a j) (a (j+1)))] fun _ ↦ r (j+1) := by
      rw [uIoc_of_le (hlen j)]
      apply (ae_restrict_iff' measurableSet_Ioc).2
      exact Eventually.of_forall fun s hs ↦ congrArg r (meshDate_on_cell hT hs)
    exact (intervalIntegrable_const (c := r (j+1))).congr hEq.symm
  have hS := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := T)
    (fun j _ ↦ hInt j)
  simp_rw [hcell] at hS
  simp only [a,Nat.cast_zero,zero_div,div_self hR.ne',←Finset.sum_div] at hS
  rw [←hS]
  congr 1
  exact Finset.sum_bij (fun j hj ↦ j+1)
    (by intro j hj; exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le j), Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩)
    (by intro j _ i _ h; change j+1 = i+1 at h; exact Nat.add_right_cancel h)
    (by intro j hj; have h := Finset.mem_Icc.mp hj; exact ⟨j-1,Finset.mem_range.mpr (by omega),Nat.sub_add_cancel h.1⟩)
    (by intros; rfl)

/-- A bounded triangular array of date risks converges after averaging, provided
its values converge along sequences of dates tending to each positive fraction
of the horizon. No uniform-in-time limit or continuity at time zero is assumed. -/
theorem bounded_dateAverage_tendsto {r : ℕ → ℕ → ℝ} {f : ℝ → ℝ} (C : ℝ)
    (hb : ∀ᶠ T : ℕ in atTop, ∀ t ∈ Finset.Icc 1 T, |r T t| ≤ C)
    (h : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ t : ℕ → ℕ, Tendsto t atTop atTop →
      Tendsto (fun T ↦ (t T:ℝ)/(T:ℝ)) atTop (𝓝 s) →
      (∀ᶠ T in atTop, t T ∈ Finset.Icc 1 T) →
      Tendsto (fun T ↦ r T (t T)) atTop (𝓝 (f s))) :
    Tendsto (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, r T t)/(T:ℝ)) atTop
      (𝓝 (∫ s in (0:ℝ)..1, f s)) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have H := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (μ := volume.restrict (Set.Ioc (0:ℝ) 1)) (F := fun T s ↦ r T (meshDate T s)) (f := f)
    (fun _ ↦ C) (Eventually.of_forall fun T ↦ (measurable_meshStep T (r T)).aestronglyMeasurable)
    ?_ (integrable_const C) ?_
  · refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact meshStep_integral_eq hT (r T)
  · filter_upwards [eventually_gt_atTop (0:ℕ),hb] with T hT hB
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Eventually.of_forall fun s hs ↦ by simpa [Real.norm_eq_abs] using hB _ (meshDate_mem hT hs)
  · apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Eventually.of_forall fun s hs ↦ h s hs _ (meshDate_tendsto_atTop hs.1)
      (meshDate_ratio_tendsto hs.1.le) ((eventually_gt_atTop (0:ℕ)).mono fun _ ht ↦ meshDate_mem ht hs)

#print axioms meshStep_integral_eq
#print axioms bounded_dateAverage_tendsto
end
end MathProofs.SequentialRobustLearning
