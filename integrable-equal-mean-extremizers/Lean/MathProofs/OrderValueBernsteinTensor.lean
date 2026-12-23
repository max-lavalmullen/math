import MathProofs.OrderValueBernsteinRows

namespace OrderValue
noncomputable section
open scoped BigOperators

abbrev BernsteinTensor := Fin 5 → Fin 5 → Fin 4 → ℤ

def tensorEval (p : BernsteinTensor) (x y z : ℝ) : ℝ :=
  ∑ i,∑ j,∑ k,(p i j k : ℝ)*basis4 x i*basis4 y j*basis3 z k

theorem tensorEval_nonneg (p : BernsteinTensor) (hp : ∀ i j k, 0≤p i j k)
    {x y z : ℝ} (x0 : 0≤x) (x1 : x≤1) (y0 : 0≤y) (y1 : y≤1) (z0 : 0≤z) (z1 : z≤1) :
    0≤tensorEval p x y z := by
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  apply Finset.sum_nonneg; intro k _
  exact mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast hp i j k)
    (basis4_nonneg _ x0 x1 i)) (basis4_nonneg _ y0 y1 j)) (basis3_nonneg _ z0 z1 k)

def tensorXL (p : BernsteinTensor) : BernsteinTensor := fun i j k => row4L (fun i => p i j k) i
def tensorXR (p : BernsteinTensor) : BernsteinTensor := fun i j k => row4R (fun i => p i j k) i
def tensorYL (p : BernsteinTensor) : BernsteinTensor := fun i j k => row4L (fun j => p i j k) j
def tensorYR (p : BernsteinTensor) : BernsteinTensor := fun i j k => row4R (fun j => p i j k) j
def tensorZL (p : BernsteinTensor) : BernsteinTensor := fun i j k => row3L (p i j) k
def tensorZR (p : BernsteinTensor) : BernsteinTensor := fun i j k => row3R (p i j) k

private theorem eval_x (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval p x y z = ∑ j,∑ k,(∑ i,(p i j k : ℝ)*basis4 x i)*basis4 y j*basis3 z k := by
  unfold tensorEval
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem eval_y (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval p x y z = ∑ i,∑ k,(∑ j,(p i j k : ℝ)*basis4 y j)*basis4 x i*basis3 z k := by
  unfold tensorEval
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem eval_z (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval p x y z = ∑ i,∑ j,(∑ k,(p i j k : ℝ)*basis3 z k)*basis4 x i*basis4 y j := by
  unfold tensorEval
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem eval_tensorXL (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval (tensorXL p) x y z=16*tensorEval p (x/2) y z := by
  rw [eval_x,eval_x]
  simp only [tensorXL,eval_row4L,mul_assoc,← Finset.mul_sum]

#print axioms eval_tensorXL

theorem eval_tensorXR (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval (tensorXR p) x y z=16*tensorEval p ((1+x)/2) y z := by
  rw [eval_x,eval_x]
  simp only [tensorXR,eval_row4R,mul_assoc,← Finset.mul_sum]

#print axioms eval_tensorXR

theorem eval_tensorYL (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval (tensorYL p) x y z=16*tensorEval p x (y/2) z := by
  rw [eval_y,eval_y]
  simp only [tensorYL,eval_row4L,mul_assoc,← Finset.mul_sum]

#print axioms eval_tensorYL

theorem eval_tensorYR (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval (tensorYR p) x y z=16*tensorEval p x ((1+y)/2) z := by
  rw [eval_y,eval_y]
  simp only [tensorYR,eval_row4R,mul_assoc,← Finset.mul_sum]

#print axioms eval_tensorYR

theorem eval_tensorZL (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval (tensorZL p) x y z=8*tensorEval p x y (z/2) := by
  rw [eval_z,eval_z]
  simp only [tensorZL,eval_row3L,mul_assoc,← Finset.mul_sum]

#print axioms eval_tensorZL

theorem eval_tensorZR (p : BernsteinTensor) (x y z : ℝ) :
    tensorEval (tensorZR p) x y z=8*tensorEval p x y ((1+z)/2) := by
  rw [eval_z,eval_z]
  simp only [tensorZR,eval_row3R,mul_assoc,← Finset.mul_sum]

#print axioms eval_tensorZR

end
end OrderValue
