import MathProofs.WassersteinChartEnergyIdentification
import MathProofs.WassersteinRellichField

/-! Exact projected Rellich and Poisson flux at a zero tangential trace.
The outward sign is opposite the upward graph flux. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)

def graphPoissonProjected (q : X) (w : X × ℝ) : ℝ := w.2-inner ℝ q w.1

def euclideanRellichQuadratic (v b : E) : E :=
  ‖v‖^2 • b - (2*inner ℝ v b) • v

theorem graphProjected_zero_tangent (i : Fin (d+1)) (q : X) (b : ℝ) :
    let A := rellichVerticalSplit i
    let v : E := A (-(b • q),b)
    let vert : E := A (0,1)
    graphPoissonProjected q (A.symm v) = (1+‖q‖^2)*b ∧
      graphPoissonProjected q (A.symm (euclideanRellichQuadratic v vert)) =
        -((1+‖q‖^2)*b^2) := by
  let A := rellichVerticalSplit i
  let v : E := A (-(b • q),b)
  let vert : E := A (0,1)
  have normv : ‖v‖^2 = (1+‖q‖^2)*b^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (A (-(b • q),b)) (A (-(b • q),b)) = _
    rw [rellichVerticalSplit_inner i]
    simp only [inner_neg_left,inner_neg_right,neg_neg,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have iv : inner ℝ v vert = b := by
    change inner ℝ (A (-(b • q),b)) (A (0,1)) = _
    rw [rellichVerticalSplit_inner i]
    simp
  constructor
  · change graphPoissonProjected q (A.symm v) = _
    rw [show v = A (-(b • q),b) from rfl,A.symm_apply_apply]
    simp only [graphPoissonProjected,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  · change graphPoissonProjected q (A.symm (euclideanRellichQuadratic v vert)) = _
    rw [euclideanRellichQuadratic, iv,normv,map_sub,map_smul,map_smul,
      show v = A (-(b • q),b) from rfl,show vert = A (0,1) from rfl,A.symm_apply_apply,A.symm_apply_apply]
    change (((1+‖q‖^2)*b^2)*1 - (2*b)*b) - inner ℝ q
      ((((1+‖q‖^2)*b^2) • (0:X)) - (2*b) • (-(b • q))) = _
    simp only [
      smul_zero,zero_sub,smul_neg,neg_neg,smul_eq_mul,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,mul_one]
    ring

theorem projected_poisson_square_control {q : X} {L b : ℝ} (bound : ‖q‖ ≤ L) :
    ((1+‖q‖^2)*b)^2 ≤ (1+L^2)*((1+‖q‖^2)*b^2) := by
  have Q := pow_le_pow_left₀ (norm_nonneg _) bound 2
  have A := mul_le_mul_of_nonneg_right (add_le_add_left Q 1)
    (show 0 ≤ (1+‖q‖^2)*b^2 by positivity)
  convert A using 1 <;> ring

#print axioms graphProjected_zero_tangent
#print axioms projected_poisson_square_control
end
end WassersteinHarmonicMapUniqueness
