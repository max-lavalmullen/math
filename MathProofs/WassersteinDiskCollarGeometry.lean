import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Exact two-dimensional disk collar geometry. A point with small
squared radial depth admits a signed coordinate chart with a uniformly
controlled inward height. -/
open Set
namespace WassersteinHarmonicMapUniqueness

theorem disk_collar_inward_height {x y : ℝ} (h : x^2+y^2 < 1) (hy : (1:ℝ)/2 ≤ |y|) :
    0 < Real.sqrt (1-x^2)-|y| ∧
      Real.sqrt (1-x^2)-|y| ≤ 2*(1-(x^2+y^2)) ∧ x^2 < (3:ℝ)/4 := by
  have hb : 0 ≤ 1-x^2 := by nlinarith [sq_nonneg y]
  have ss := Real.sq_sqrt hb
  have nn := Real.sqrt_nonneg (1-x^2)
  have ys : (1:ℝ)/4 ≤ y^2 := by
    calc (1:ℝ)/4 = ((1:ℝ)/2)^2 := by norm_num
         _ ≤ |y|^2 := pow_le_pow_left₀ (by norm_num) hy _
         _ = y^2 := sq_abs _
  have ha := sq_abs y
  have hp : |y| < Real.sqrt (1-x^2) := by
    by_contra! H
    have L := pow_le_pow_left₀ nn H 2
    linarith
  have eq : (Real.sqrt (1-x^2)-|y|)*(Real.sqrt (1-x^2)+|y|) = 1-(x^2+y^2) := by
    calc _ = (Real.sqrt (1-x^2))^2-|y|^2 := by ring
         _ = _ := by rw [ss,ha]; ring
  have E := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.sqrt (1-x^2)+|y| by linarith)
    (sub_nonneg.mpr hp.le)
  exact ⟨sub_pos.mpr hp,by linarith,by linarith⟩

theorem disk_collar_choose_chart {x y δ : ℝ} (hδ : δ ≤ (1:ℝ)/4)
    (h : 0 < 1-(x^2+y^2) ∧ 1-(x^2+y^2) ≤ 2*δ) :
    ((1:ℝ)/2 ≤ |y| ∧ x^2 < (3:ℝ)/4 ∧ 0 < Real.sqrt (1-x^2)-|y| ∧
      Real.sqrt (1-x^2)-|y| ≤ 4*δ) ∨
    ((1:ℝ)/2 ≤ |x| ∧ y^2 < (3:ℝ)/4 ∧ 0 < Real.sqrt (1-y^2)-|x| ∧
      Real.sqrt (1-y^2)-|x| ≤ 4*δ) := by
  by_cases hy : (1:ℝ)/2 ≤ |y|
  · obtain ⟨p,b,s⟩ := disk_collar_inward_height (by linarith [h.1] : x^2+y^2 < 1) hy
    exact Or.inl ⟨hy,s,p,by linarith [h.2]⟩
  · have hx : (1:ℝ)/2 ≤ |x| := by
      by_contra! hx
      have X := pow_lt_pow_left₀ hx (abs_nonneg x) (by decide : (2:ℕ) ≠ 0)
      have Y := pow_lt_pow_left₀ (lt_of_not_ge hy) (abs_nonneg y) (by decide : (2:ℕ) ≠ 0)
      rw [sq_abs] at X Y
      norm_num at X Y
      linarith [h.2]
    obtain ⟨p,b,s⟩ := disk_collar_inward_height (by linarith [h.1] : y^2+x^2 < 1) hx
    exact Or.inr ⟨hx,s,p,by linarith [h.2]⟩

#print axioms disk_collar_inward_height
#print axioms disk_collar_choose_chart
end WassersteinHarmonicMapUniqueness
