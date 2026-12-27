import MathProofs.CorrelationGapBlockGridSmall02
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small2:(featureMatrix Small2.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small2.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small2
theorem matrix_det_small3:(featureMatrix Small3.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small3.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small3
theorem matrix_det_small4:(featureMatrix Small4.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small4.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small4
theorem matrix_det_small5:(featureMatrix Small5.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small5.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small5
theorem matrix_det_small6:(featureMatrix Small6.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small6.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small6
end
end MathProofs.CorrelationGapBlockGridReduction
