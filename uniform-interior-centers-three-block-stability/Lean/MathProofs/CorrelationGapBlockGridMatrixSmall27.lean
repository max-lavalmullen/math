import MathProofs.CorrelationGapBlockGridSmall27
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small27:(featureMatrix Small27.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small27.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small27
theorem matrix_det_small28:(featureMatrix Small28.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small28.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small28
theorem matrix_det_small29:(featureMatrix Small29.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small29.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small29
theorem matrix_det_small30:(featureMatrix Small30.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small30.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small30
theorem matrix_det_small31:(featureMatrix Small31.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small31.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small31
end
end MathProofs.CorrelationGapBlockGridReduction
