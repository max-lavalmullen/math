import MathProofs.OrderValueDyadic
namespace FourBernoulliIntervals
noncomputable section
def InBounds (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

def Q : ℤ := 281474976710656
abbrev B := OrderValueDyadic.IB
noncomputable def val (n : ℤ) : ℝ := (n : ℝ)/(Q : ℝ)
def Inside (b : B) (x : ℝ) : Prop := InBounds (val b.lo) (val b.hi) x

theorem qpos : (0 : ℝ) < Q := by norm_num [Q]
theorem qpos_int : (0 : ℤ) < Q := by decide

theorem val_mon : Monotone val := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) qpos.le

end
end FourBernoulliIntervals
