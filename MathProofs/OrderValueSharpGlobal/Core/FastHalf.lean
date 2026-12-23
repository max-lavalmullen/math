import MathProofs.OrderValueSharpGlobal.Core.StrongEval
namespace SharpIntervals

def halfFast (a : B) : B :=
  if a.lo ≤ a.hi then ⟨a.lo/2,OrderValueDyadic.up a.hi 2⟩ else mul a haf

theorem halfFast_eq (a : B) : halfFast a = mul a haf := by
  unfold halfFast
  split
  · rename_i h
    have r : haf = ⟨140737488355328,140737488355328⟩ := rfl
    rw [r]
    unfold mul lo4 hi4
    dsimp only
    have H := mul_le_mul_of_nonneg_right h (by decide : (0 : ℤ) ≤ 140737488355328)
    rw [min_self,min_self,min_eq_left H,max_self,max_self,max_eq_right H]
    have E : Q = 140737488355328*2 := rfl
    rw [E]
    congr 1
    · rw [Int.mul_comm a.lo]
      exact (Int.mul_ediv_mul_of_pos a.lo 2 (by decide)).symm
    · unfold OrderValueDyadic.up
      rw [Int.mul_comm a.hi,←Int.mul_neg]
      rw [Int.mul_ediv_mul_of_pos _ _ (by decide : (0 : ℤ) < 140737488355328)]
  · rfl

#print axioms halfFast_eq
end SharpIntervals
