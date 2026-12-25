import MathProofs.CorrelationGapBlockGridSmall37
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small37:(featureMatrix Small37.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small37.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small37
theorem matrix_det_small38:(featureMatrix Small38.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small38.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small38
theorem matrix_det_small39:(featureMatrix Small39.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small39.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small39
theorem matrix_det_small40:(featureMatrix Small40.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small40.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small40
theorem matrix_det_small41:(featureMatrix Small41.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small41.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small41
end
end MathProofs.CorrelationGapBlockGridReduction
