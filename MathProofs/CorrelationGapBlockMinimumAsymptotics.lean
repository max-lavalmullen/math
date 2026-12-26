import MathProofs.CorrelationGapBlockMinimumAll
import MathProofs.CorrelationGapBlockMinimumRate
namespace MathProofs.CorrelationGapBlockGridReduction
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 0

def minLoss (L : ℕ) : ℝ := 19/27 - sharpMinValue L

theorem minLoss_zero (m : ℕ) (hm : 2 ≤ m) :
    minLoss (3*m) = loss0 m := by
  have Q : (3*m)/3=m := by omega
  unfold minLoss sharpMinValue loss0
  simp [Q,show m ≠ 0 by omega,show (3*m)%3=0 by omega,show 3*m≠ 1 by omega,show 3*m≠ 2 by omega,
    show 3*m≠ 3 by omega,show 3*m≠ 4 by omega,show 3*m≠ 5 by omega]
  push_cast
  ring

theorem minLoss_one (m : ℕ) (hm : 2 ≤ m) :
    minLoss (3*m+1) = loss1 m := by
  have Q : (3*m+1)/3=m := by omega
  unfold minLoss sharpMinValue loss1
  simp [Q,show m ≠ 0 by omega,show (3*m+1)%3=1 by omega,show 3*m+1≠ 1 by omega,show 3*m+1≠ 2 by omega,
    show 3*m+1≠ 3 by omega,show 3*m+1≠ 4 by omega,show 3*m+1≠ 5 by omega]
  push_cast
  ring

theorem minLoss_two (m : ℕ) (hm : 2 ≤ m) :
    minLoss (3*m+2) = loss2 m := by
  have Q : (3*m+2)/3=m := by omega
  unfold minLoss sharpMinValue loss2
  simp [Q,show m ≠ 0 by omega,show (3*m+2)%3=2 by omega,show 3*m+2≠ 1 by omega,show 3*m+2≠ 2 by omega,
    show 3*m+2≠ 3 by omega,show 3*m+2≠ 4 by omega,show 3*m+2≠ 5 by omega]
  push_cast
  ring

/-- Uniform second-order approximation, including the five small sizes. -/
theorem all_sizes_rate (L : ℕ) (hL : 0 < L) :
    0 ≤ 8/81-(L:ℝ)*minLoss L ∧ 8/81-(L:ℝ)*minLoss L ≤ 32/(243*(L:ℝ)) := by
  by_cases H : L < 6
  · interval_cases L <;> norm_num [minLoss,sharpMinValue] at *
  · let m:=L/3
    have hm : 2 ≤ m := by dsimp [m];omega
    have M : (2:ℝ) ≤ m := by exact_mod_cast hm
    have R : L=3*m+L%3 := by dsimp [m];omega
    have I : L%3< 3 := Nat.mod_lt _ (by decide)
    have E : L%3=0∨L%3=1∨L%3=2 := by omega
    rcases E with E|E|E
    · have h : L=3*m := by omega
      rw [h,minLoss_zero m hm]
      push_cast
      simpa using residue_rate0 m M
    · have h : L=3*m+1 := by omega
      rw [h,minLoss_one m hm]
      push_cast
      exact residue_rate1 m M
    · have h : L=3*m+2 := by omega
      rw [h,minLoss_two m hm]
      push_cast
      exact residue_rate2 m M

theorem uniform_constant_sharp (C : ℝ) (hC : C < 32/243) :
    ∃ L : ℕ, 0 < L ∧ C/(L:ℝ) < 8/81-(L:ℝ)*minLoss L := by
  let e : ℝ := 32/243-C
  have he : 0 < e := by dsimp [e];linarith
  obtain ⟨n,hn⟩:=exists_nat_gt (80/(243*e))
  let m := n+2
  have hm : 2 ≤ m := by dsimp [m];omega
  have M : (2:ℝ) ≤ m := by exact_mod_cast hm
  have MN : (n:ℝ) ≤ m := by exact_mod_cast (show n ≤ m by dsimp [m];omega)
  have he' : 0 < 243*e := by positivity
  have A : 80 < (n:ℝ)*(243*e) := (div_lt_iff₀ he').mp hn
  have B : (n:ℝ) ≤ 9*(m:ℝ)+4 := by linarith
  have D : 0 < 243*(9*(m:ℝ)+4) := by positivity
  have F : 80/(243*(9*(m:ℝ)+4)) < e := by
    apply (div_lt_iff₀ D).mpr
    have P := mul_le_mul_of_nonneg_right B he'.le
    nlinarith only [A,P]
  refine ⟨3*m+2,by omega,?_⟩
  rw [minLoss_two m hm]
  push_cast
  have LM : 0 < (3*(m:ℝ)+2) := by linarith
  apply (div_lt_iff₀ LM).mpr
  rw [mul_comm (8/81-(3*(m:ℝ)+2)*loss2 m), residue2_second_order m M]
  dsimp [e] at F
  linarith

theorem minLoss_limit : Tendsto (fun L : ℕ => (L:ℝ)*minLoss L) atTop (𝓝 (8/81)) := by
  have E : Tendsto (fun L : ℕ => (8/81:ℝ)-(L:ℝ)*minLoss L) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact eventually_atTop.2 ⟨1,fun L hL=>(all_sizes_rate L (by omega)).1⟩
    · exact eventually_atTop.2 ⟨1,fun L hL=> (all_sizes_rate L (by omega)).2⟩
    · convert tendsto_const_div_atTop_nhds_zero_nat (32/243) using 1
      funext L
      ring
  have T : Tendsto (fun L : ℕ => (8/81:ℝ)-(8/81-(L:ℝ)*minLoss L)) atTop (𝓝 (8/81-0)) := tendsto_const_nhds.sub E
  convert T using 1
  · funext L;ring
  · ring

#print axioms minLoss_limit
#print axioms all_sizes_rate
#print axioms uniform_constant_sharp
end
end MathProofs.CorrelationGapBlockGridReduction
