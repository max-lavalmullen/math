import MathProofs.SequentialOracleGridCertificateW39
open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 2500000

theorem oraclePrefix_variable_grid_lower_w45 {n : ℕ} {a : ℝ} (T L : ℕ → ℝ)
    (h0 : T 0 = 0) (hstep : ∀ j < n, T j ≤ T (j+1))
    (ha : T n ≤ a) (hL : ∀ j < n, L j ≤ oracleH (T (j+1))) :
    (∑ j ∈ Finset.range n, (((T (j+1))^4-(T j)^4)/2)*(L j)) ≤ oracleSlopePrefix a := by
  have hT : ∀ m ≤ n, (0:ℝ) ≤ T m := by
    intro m
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      intro hm
      exact (ih (Nat.le_of_succ_le hm)).trans (hstep m (Nat.lt_of_succ_le hm))
  have claim : ∀ m ≤ n,
      (∑ j ∈ Finset.range m, (((T (j+1))^4-(T j)^4)/2)*(L j)) ≤
      oracleSlopePrefix (T m) := by
    intro m
    induction m with
    | zero => intro _; simp [oracleSlopePrefix,h0]
    | succ m ih =>
      intro hmn
      have hD : Continuous (fun t : ℝ ↦ 2*t^3*oracleH t) := by
        have hC := continuous_oracleH
        fun_prop
      have hz := hT m (Nat.le_of_succ_le hmn)
      have hOrd := hstep m (Nat.lt_of_succ_le hmn)
      have hA := intervalIntegral.integral_add_adjacent_intervals
        (hD.intervalIntegrable (μ:=volume) (0:ℝ) (T m))
        (hD.intervalIntegrable (μ:=volume) (T m) (T (m+1)))
      have hEq : oracleSlopePrefix (T m) +
          (∫ t in (T m)..(T (m+1)), 2*t^3*oracleH t) =
          oracleSlopePrefix (T (m+1)) := hA
      rw [Finset.sum_range_succ,←hEq]
      exact add_le_add (ih (Nat.le_of_succ_le hmn))
        (oraclePrefix_interval_lower_w39 hz hOrd (hL m (Nat.lt_of_succ_le hmn)))
  exact (claim n le_rfl).trans (oraclePrefix_mono_w38 (hT n le_rfl) ha)

theorem oraclePrefix_sparse_dyadic_w45 {n : ℕ} {a s : ℝ} (idx : ℕ → ℕ)
    (hs : 0 ≤ s) (h0 : idx 0 = 0) (hstep : ∀ j < n, idx j ≤ idx (j+1))
    (ha : (idx n:ℝ)*s ≤ a) (hcap : (idx n:ℝ)*s ≤ 11/4)
    (A D : ℕ → DyadicBox)
    (hA : ∀ j < n, (A j).Holds ((idx (j+1):ℝ)*s))
    (hD : ∀ j < n, oracleShortBoxW39 (A j) = some (D j)) :
    (∑ j ∈ Finset.range n,
      (((idx (j+1):ℝ)*s)^4-((idx j:ℝ)*s)^4)/2*((D j).lower-48/10^9)) ≤
      oracleSlopePrefix a := by
  have hmon (k r : ℕ) (hkr : k ≤ r) (hr : r ≤ n) : idx k ≤ idx r := by
    induction r, hkr using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      have hb' : b ≤ n := (Nat.le_succ b).trans hr
      exact (ih hb').trans (hstep b (lt_of_lt_of_le (Nat.lt_succ_self b) hr))
  refine oraclePrefix_variable_grid_lower_w45 (fun j ↦ (idx j:ℝ)*s)
    (fun j ↦ (D j).lower-48/10^9) (by simp [h0]) (fun j hj ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hstep j hj) hs) ha ?_
  intro j hj
  have hz : 0 ≤ (idx (j+1):ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs
  refine exact_oracle_H_lower_w39 (hA j hj) ?_ (hD j hj)
  rw [abs_of_nonneg hz]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hmon (j+1) n (Nat.succ_le_of_lt hj) le_rfl) hs).trans hcap

def sparseFourthW45 (idx : ℕ → ℕ) (j : ℕ) : ℤ :=
  (idx (j+1):ℤ)^4-(idx j:ℤ)^4

theorem sparseFourth_telescope_w45 (idx : ℕ → ℕ) (n : ℕ) (h0 : idx 0 = 0) :
    (∑ j ∈ Finset.range n, sparseFourthW45 idx j) = (idx n:ℤ)^4 := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_range_succ,ih,sparseFourthW45]; ring

theorem oracle_sparse_scalar_identity_w45 (idx : ℕ → ℕ) (n : ℕ) (h0 : idx 0 = 0)
    (s ε : ℝ) (D : ℕ → DyadicBox) :
    (∑ j ∈ Finset.range n, (((idx (j+1):ℝ)*s)^4-((idx j:ℝ)*s)^4)/2*((D j).lower-ε)) =
      ((∑ j ∈ Finset.range n, sparseFourthW45 idx j*(D j).lo : ℤ):ℝ) * s^4/(2*scale) -
        ε*((idx n:ℝ)*s)^4/2 := by
  have h (j : ℕ) :
      (((idx (j+1):ℝ)*s)^4-((idx j:ℝ)*s)^4)/2*((D j).lower-ε) =
      ((((sparseFourthW45 idx j*(D j).lo : ℤ):ℝ)/(scale:ℝ))-
        (sparseFourthW45 idx j:ℝ)*ε)*(s^4/2) := by
    unfold sparseFourthW45 lower
    push_cast
    ring
  simp_rw [h]
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_mul,
    ←Int.cast_sum,←Int.cast_sum,sparseFourth_telescope_w45 idx n h0]
  push_cast
  ring

#print axioms oraclePrefix_sparse_dyadic_w45
#print axioms oracle_sparse_scalar_identity_w45
end
end MathProofs.SequentialRobustLearning
