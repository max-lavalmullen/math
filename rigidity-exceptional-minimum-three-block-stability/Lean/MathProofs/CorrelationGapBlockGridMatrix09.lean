import MathProofs.CorrelationGapBlockGridData09
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction.Case09
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det (n:ℕ):(featureMatrix (counts n)).det=(coeff n).e:=by
  simp [det4,featureMatrix,countRaw,counts,sum3,sq3,cross3,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  have C:1≤center n:=by unfold center;omega
  simp [Nat.cast_sub C,coeff,size,center,active]
  push_cast
  ring
#print axioms matrix_det
end
end MathProofs.CorrelationGapBlockGridReduction.Case09
