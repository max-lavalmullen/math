import MathProofs.WassersteinFlattenedRellichTraceAlgebra
import MathProofs.WassersteinChartEnergyIdentification

/-! The upward projected Rellich quadratic diagonalizes in flattened
gradient coordinates, even before imposing the Dirichlet trace. -/
open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

theorem graphProjected_rellich_diagonal (i : Fin (d+1)) (q : X) (a : X) (b : ℝ) :
    let A := rellichVerticalSplit i
    let v : E := A (a-b • q,b)
    let vert : E := A (0,1)
    graphPoissonProjected q (A.symm (euclideanRellichQuadratic v vert)) =
      ‖a‖^2-(1+‖q‖^2)*b^2 := by
  let A := rellichVerticalSplit i
  let v : E := A (a-b • q,b)
  let vert : E := A (0,1)
  have normv : ‖v‖^2 = ‖a‖^2-2*b*inner ℝ q a+b^2*‖q‖^2+b^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (A (a-b • q,b)) (A (a-b • q,b)) = _
    rw [rellichVerticalSplit_inner i]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [real_inner_comm a q]
    ring
  have iv : inner ℝ v vert = b := by
    change inner ℝ (A (a-b • q,b)) (A (0,1)) = _
    rw [rellichVerticalSplit_inner i]
    simp
  change graphPoissonProjected q (A.symm (euclideanRellichQuadratic v vert)) = _
  rw [euclideanRellichQuadratic,iv,map_sub,map_smul,map_smul,
    show v = A (a-b • q,b) from rfl,show vert = A (0,1) from rfl,A.symm_apply_apply,A.symm_apply_apply]
  change ‖v‖^2*1 - (2*b)*b - inner ℝ q ((‖v‖^2 • (0:X)) - (2*b) • (a-b • q)) = _
  rw [normv]
  simp only [smul_zero,zero_sub,inner_neg_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem graphProjected_green_linear (i : Fin (d+1)) (q : X) (a : X) (b : ℝ) :
    let A := rellichVerticalSplit i
    let v : E := A (a-b • q,b)
    graphPoissonProjected q (A.symm v) = (1+‖q‖^2)*b-inner ℝ q a := by
  let A := rellichVerticalSplit i
  change graphPoissonProjected q (A.symm (A (a-b • q,b))) = _
  rw [A.symm_apply_apply]
  simp only [graphPoissonProjected,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

#print axioms graphProjected_rellich_diagonal
#print axioms graphProjected_green_linear
end
end WassersteinHarmonicMapUniqueness
