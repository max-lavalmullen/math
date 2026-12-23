import MathProofs.ThreeWiseSharp.SixEightProfile
import Mathlib.Tactic.IntervalCases
namespace EvenTVBalance
noncomputable section
def select6 (l : ℝ) : ℕ := if l≤(1/2:ℝ) then 3 else if l≤(2/3:ℝ) then 2 else 1
theorem select6_min (k : ℕ) (hk₀ : 1≤k) (hk₁ : k<6)
    (l : ℝ) (hl : 0≤l) (hf : l≤((6-k:ℕ):ℝ)/6) :
    branchScore 6 (select6 l) l ≤ branchScore 6 k l := by
  unfold select6
  by_cases h3 : l≤(1/2:ℝ)
  · rw [if_pos h3]
    interval_cases k
    · exact branch6_3_over_1 l (by linarith only [hl]) (by exact h3)
    · exact branch6_3_over_2 l (by linarith only [hl]) (by exact h3)
    · exact le_rfl
    · exact branch6_3_over_4 l (by linarith only [hl]) (by norm_num at hf; linarith only [hf])
    · exact branch6_3_over_5 l (by linarith only [hl]) (by norm_num at hf; linarith only [hf])
  · rw [if_neg h3]
    by_cases h2 : l≤(2/3:ℝ)
    · rw [if_pos h2]
      interval_cases k
      · exact branch6_2_over_1 l (by linarith only [lt_of_not_ge h3]) (by exact h2)
      · exact le_rfl
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
    · rw [if_neg h2]
      interval_cases k
      · exact le_rfl
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
#print axioms select6_min
def select8 (l : ℝ) : ℕ := if l≤(1/2:ℝ) then 4 else if l≤(5/8:ℝ) then 3 else if l≤(3/4:ℝ) then 2 else 1
theorem select8_min (k : ℕ) (hk₀ : 1≤k) (hk₁ : k<8)
    (l : ℝ) (hl : 0≤l) (hf : l≤((8-k:ℕ):ℝ)/8) :
    branchScore 8 (select8 l) l ≤ branchScore 8 k l := by
  unfold select8
  by_cases h4 : l≤(1/2:ℝ)
  · rw [if_pos h4]
    interval_cases k
    · exact branch8_4_over_1 l (by linarith only [hl]) (by exact h4)
    · exact branch8_4_over_2 l (by linarith only [hl]) (by exact h4)
    · exact branch8_4_over_3 l (by linarith only [hl]) (by exact h4)
    · exact le_rfl
    · exact branch8_4_over_5 l (by linarith only [hl]) (by norm_num at hf; linarith only [hf])
    · exact branch8_4_over_6 l (by linarith only [hl]) (by norm_num at hf; linarith only [hf])
    · exact branch8_4_over_7 l (by linarith only [hl]) (by norm_num at hf; linarith only [hf])
  · rw [if_neg h4]
    by_cases h3 : l≤(5/8:ℝ)
    · rw [if_pos h3]
      interval_cases k
      · exact branch8_3_over_1 l (by linarith only [lt_of_not_ge h4]) (by exact h3)
      · exact branch8_3_over_2 l (by linarith only [lt_of_not_ge h4]) (by exact h3)
      · exact le_rfl
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h4]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h4]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h4]
      · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h4]
    · rw [if_neg h3]
      by_cases h2 : l≤(3/4:ℝ)
      · rw [if_pos h2]
        interval_cases k
        · exact branch8_2_over_1 l (by linarith only [lt_of_not_ge h3]) (by exact h2)
        · exact le_rfl
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h3]
      · rw [if_neg h2]
        interval_cases k
        · exact le_rfl
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
        · norm_num at hf; exfalso; linarith only [hf,lt_of_not_ge h2]
#print axioms select8_min
end
end EvenTVBalance
