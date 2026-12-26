import MathProofs.CorrelationGapBlockGridActual
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
open Finset
noncomputable section
set_option maxHeartbeats 1500000
def featureMatrix (counts:Fin 4→Fin 3→ℕ):Matrix (Fin 4) (Fin 4) ℝ:=
  fun v=>![1,sum3 (countRaw counts v),sq3 (countRaw counts v),cross3 (countRaw counts v)]
theorem det4 (A:Matrix (Fin 4) (Fin 4) ℝ):
    A.det =
      A 0 0*(A 1 1*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 1*A 3 3-A 2 3*A 3 1)+A 1 3*(A 2 1*A 3 2-A 2 2*A 3 1)) -
      A 0 1*(A 1 0*(A 2 2*A 3 3-A 2 3*A 3 2)-A 1 2*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 2-A 2 2*A 3 0)) +
      A 0 2*(A 1 0*(A 2 1*A 3 3-A 2 3*A 3 1)-A 1 1*(A 2 0*A 3 3-A 2 3*A 3 0)+A 1 3*(A 2 0*A 3 1-A 2 1*A 3 0)) -
      A 0 3*(A 1 0*(A 2 1*A 3 2-A 2 2*A 3 1)-A 1 1*(A 2 0*A 3 2-A 2 2*A 3 0)+A 1 2*(A 2 0*A 3 1-A 2 1*A 3 0)):=by
  simp [Matrix.det_succ_row_zero A,Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  ring
#print axioms det4
end
end MathProofs.CorrelationGapBlockGridReduction
