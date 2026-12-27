import MathProofs.CorrelationGapBlockGridSmall47
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small47:(featureMatrix Small47.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small47.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small47
theorem matrix_det_small48:(featureMatrix Small48.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small48.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small48
theorem matrix_det_small49:(featureMatrix Small49.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small49.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small49
theorem matrix_det_small50:(featureMatrix Small50.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small50.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small50
theorem matrix_det_small51:(featureMatrix Small51.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small51.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small51
end
end MathProofs.CorrelationGapBlockGridReduction
