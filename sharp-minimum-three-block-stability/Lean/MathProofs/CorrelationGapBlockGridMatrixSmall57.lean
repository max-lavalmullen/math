import MathProofs.CorrelationGapBlockGridSmall57
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small57:(featureMatrix Small57.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small57.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small57
theorem matrix_det_small58:(featureMatrix Small58.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small58.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small58
theorem matrix_det_small59:(featureMatrix Small59.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small59.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small59
theorem matrix_det_small60:(featureMatrix Small60.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small60.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small60
theorem matrix_det_small61:(featureMatrix Small61.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small61.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small61
end
end MathProofs.CorrelationGapBlockGridReduction
