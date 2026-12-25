import MathProofs.CorrelationGapBlockGridSmall67
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small67:(featureMatrix Small67.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small67.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small67
theorem matrix_det_small68:(featureMatrix Small68.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small68.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small68
theorem matrix_det_small69:(featureMatrix Small69.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small69.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small69
theorem matrix_det_small70:(featureMatrix Small70.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small70.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small70
theorem matrix_det_small71:(featureMatrix Small71.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small71.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small71
end
end MathProofs.CorrelationGapBlockGridReduction
