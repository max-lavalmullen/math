import MathProofs.CorrelationGapBlockGridSmall12
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small12:(featureMatrix Small12.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small12.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small12
theorem matrix_det_small13:(featureMatrix Small13.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small13.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small13
theorem matrix_det_small14:(featureMatrix Small14.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small14.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small14
theorem matrix_det_small15:(featureMatrix Small15.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small15.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small15
theorem matrix_det_small16:(featureMatrix Small16.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small16.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small16
end
end MathProofs.CorrelationGapBlockGridReduction
