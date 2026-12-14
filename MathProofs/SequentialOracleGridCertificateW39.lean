import MathProofs.SequentialOraclePrefixGridLowerW39
import MathProofs.SequentialOracleShortReplayW39
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section

theorem exact_oracle_H_lower_w39 {A D : DyadicBox} {a : ℝ}
    (ha : A.Holds a) (hA : |a| ≤ 11/4) (h : oracleShortBoxW39 A = some D) :
    D.lower-48/10^9 ≤ oracleH a :=
  (sub_le_sub_right (oracle_short_box_sound_w39 ha h).1 _).trans
    (oracleH_lower_by_short_rule_w39 hA)

theorem exact_oracle_P_grid_w39 {s a : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (ha : (n:ℝ)*s ≤ a) (hS : (n:ℝ)*s ≤ 11/4) (A D : ℕ → DyadicBox)
    (hA : ∀ j < n, (A j).Holds (((j+1:ℕ):ℝ)*s))
    (hD : ∀ j < n, oracleShortBoxW39 (A j) = some (D j)) :
    (∑ j ∈ Finset.range n, ((((j+1:ℕ):ℝ)*s)^4-((j:ℝ)*s)^4)/2*((D j).lower-48/10^9)) ≤
      oracleSlopePrefix a := by
  refine oraclePrefix_grid_lower_w39 hs ha _ (fun j hj ↦ exact_oracle_H_lower_w39 (hA j hj) ?_ (hD j hj))
  have hh : 0 ≤ ((j+1:ℕ):ℝ)*s := by positivity
  rw [abs_of_nonneg hh]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj) hs).trans hS

#print axioms exact_oracle_P_grid_w39
end
end MathProofs.SequentialRobustLearning
