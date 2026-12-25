import MathProofs.CorrelationGapBlockGridSmall17
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small17:(featureMatrix Small17.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small17.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small17
theorem matrix_det_small18:(featureMatrix Small18.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small18.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small18
theorem matrix_det_small19:(featureMatrix Small19.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small19.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small19
theorem matrix_det_small20:(featureMatrix Small20.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small20.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small20
theorem matrix_det_small21:(featureMatrix Small21.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small21.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small21
end
end MathProofs.CorrelationGapBlockGridReduction
