import MathProofs.OrderValueSharp
import Mathlib.Tactic.IntervalCases

namespace OrderValue
open scoped BigOperators
noncomputable section

theorem loss_step (m j : ℕ) (hj : j<m) :
    loss m j≤loss m (j+1) ↔
      (5*(m:ℝ)+10)*(j:ℝ)*((j:ℝ)+1)≤(4*(m:ℝ)+6)*(2*(m:ℝ)-2*(j:ℝ)) := by
  rw [loss_closed m j hj.le,loss_closed m (j+1) (by omega)]
  have H : 0<(((m+1:ℕ):ℝ)*((5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6)) := by positivity
  have K : 0<(((m+1:ℕ):ℝ)*((5*(m:ℝ)+10)*((j+1:ℕ):ℝ)+4*(m:ℝ)+6)) := by positivity
  rw [div_le_div_iff₀ H K]
  push_cast
  have Hm : (0:ℝ)<(m:ℝ)+1 := by positivity
  rw [show (j:ℝ)*(2*(m:ℝ)-(j:ℝ)+1)*(((m:ℝ)+1)*((5*(m:ℝ)+10)*((j:ℝ)+1)+4*(m:ℝ)+6)) =
      ((m:ℝ)+1)*((j:ℝ)*(2*(m:ℝ)-(j:ℝ)+1)*((5*(m:ℝ)+10)*((j:ℝ)+1)+4*(m:ℝ)+6)) by ring]
  rw [show ((j:ℝ)+1)*(2*(m:ℝ)-((j:ℝ)+1)+1)*(((m:ℝ)+1)*((5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6)) =
      ((m:ℝ)+1)*(((j:ℝ)+1)*(2*(m:ℝ)-((j:ℝ)+1)+1)*((5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6)) by ring]
  rw [mul_le_mul_left Hm]
  constructor <;> intro h <;> nlinarith only [h]

theorem uniform_loss_le (m j : ℕ) (hj : j≤m) : loss m j≤1/25 := by
  rw [loss_closed m j hj]
  have HD : 0<((m+1:ℕ):ℝ)*((5*(m:ℝ)+10)*(j:ℝ)+4*(m:ℝ)+6) := by positivity
  rw [div_le_iff₀ HD]
  by_cases H : m≤6
  · interval_cases m <;> interval_cases j <;> norm_num
  · by_cases J : j=0
    · simp [J]; positivity
    have HM : (7:ℝ)≤m := by exact_mod_cast (show 7≤m by omega)
    have HJ : (1:ℝ)≤j := by exact_mod_cast Nat.pos_of_ne_zero J
    have M0 : 0≤(m:ℝ) := by positivity
    have J0 : 0≤(j:ℝ) := by positivity
    have E₁ := mul_nonneg (mul_nonneg (show (0:ℝ)≤5*(m:ℝ) by positivity) (sub_nonneg.mpr HM)) J0
    have E₂ := mul_nonneg (show 0≤25*(j:ℝ)-15 by linarith) J0
    have E₃ := mul_nonneg (show 0≤(m:ℝ)+1 by positivity) (show 0≤4*(m:ℝ)+6 by positivity)
    push_cast
    nlinarith only [E₁,E₂,E₃]

theorem uniform_family_price (m : ℕ) {n : ℕ} (X : Law n) (a b : ℝ)
    (ha : 0≤a) (hab : a≤b) : (24/25:ℝ)*revealedFamily X a b m≤hiddenFamily X a b m := by
  obtain ⟨j,hj,_,H,_⟩ := sharp_repeated_sure_family m
  have R := revealed_family_nonneg X a b m (ha.trans hab)
  have L := uniform_loss_le m j hj
  exact (mul_le_mul_of_nonneg_right (by linarith only [L]) R).trans (H X a b ha hab)

#print axioms loss_step
#print axioms uniform_family_price
end
end OrderValue
