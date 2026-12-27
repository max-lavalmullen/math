import MathProofs.CorrelationGapBlockGridSmall22
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small22:(featureMatrix Small22.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small22.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small22
theorem matrix_det_small23:(featureMatrix Small23.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small23.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small23
theorem matrix_det_small24:(featureMatrix Small24.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small24.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small24
theorem matrix_det_small25:(featureMatrix Small25.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small25.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small25
theorem matrix_det_small26:(featureMatrix Small26.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small26.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small26
end
end MathProofs.CorrelationGapBlockGridReduction
