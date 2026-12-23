import MathProofs.SequentialOracleShortBoundsW39
import MathProofs.SequentialCurvaturePointEnvelopeW38
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1300000

theorem oraclePrefix_interval_lower_w39 {l r H : ℝ} (hl : 0 ≤ l) (hr : l ≤ r)
    (hH : H ≤ oracleH r) :
    ((r^4-l^4)/2)*H ≤ ∫ t in l..r, 2*t^3*oracleH t := by
  have hC := continuous_oracleH
  have hK : Continuous (fun t : ℝ ↦ (2*t^3)*H) := by fun_prop
  have hD : Continuous (fun t : ℝ ↦ (2*t^3)*oracleH t) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ:=volume) hr (hK.intervalIntegrable _ _) (hD.intervalIntegrable _ _)
    (fun t ht ↦ mul_le_mul_of_nonneg_left
      (hH.trans (oracleH_antitone_nonneg (hl.trans ht.1) (hl.trans hr) ht.2))
      (mul_nonneg (by norm_num) (pow_nonneg (hl.trans ht.1) _)))
  have hE : (∫ t in l..r, (2*t^3)*H) = ((r^4-l^4)/2)*H := by
    simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_pow]
    ring
  exact hE ▸ h

theorem oraclePrefix_grid_lower_w39 {s a : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (ha : (n:ℝ)*s ≤ a) (L : ℕ → ℝ)
    (hL : ∀ j < n, L j ≤ oracleH ((j+1:ℕ)*s)) :
    (∑ j ∈ Finset.range n, ((((j+1:ℕ):ℝ)*s)^4-((j:ℝ)*s)^4)/2*(L j)) ≤ oracleSlopePrefix a := by
  have claim : ∀ m ≤ n,
      (∑ j ∈ Finset.range m, ((((j+1:ℕ):ℝ)*s)^4-((j:ℝ)*s)^4)/2*(L j)) ≤
      oracleSlopePrefix ((m:ℝ)*s) := by
    intro m
    induction m with
    | zero => intro _; simp [oracleSlopePrefix]
    | succ m ih =>
      intro hmn
      have hC := continuous_oracleH
      have hD : Continuous (fun t : ℝ ↦ 2*t^3*oracleH t) := by fun_prop
      have hz : 0 ≤ (m:ℝ)*s := by positivity
      have hOrd : (m:ℝ)*s ≤ ((m+1:ℕ):ℝ)*s := by
        gcongr
        exact_mod_cast Nat.le_succ m
      have hA := intervalIntegral.integral_add_adjacent_intervals (hD.intervalIntegrable (μ:=volume) (0:ℝ) ((m:ℝ)*s))
        (hD.intervalIntegrable (μ:=volume) ((m:ℝ)*s) (((m+1:ℕ):ℝ)*s))
      have hEq : oracleSlopePrefix ((m:ℝ)*s) +
          (∫ t in ((m:ℝ)*s)..(((m+1:ℕ):ℝ)*s), 2*t^3*oracleH t) =
          oracleSlopePrefix (((m+1:ℕ):ℝ)*s) := hA
      rw [Finset.sum_range_succ,←hEq]
      exact add_le_add (ih (Nat.le_of_succ_le hmn))
        (oraclePrefix_interval_lower_w39 hz hOrd (hL m (Nat.lt_of_succ_le hmn)))
  exact (claim n le_rfl).trans (oraclePrefix_mono_w38 (by positivity) ha)

#print axioms oraclePrefix_grid_lower_w39
end
end MathProofs.SequentialRobustLearning
