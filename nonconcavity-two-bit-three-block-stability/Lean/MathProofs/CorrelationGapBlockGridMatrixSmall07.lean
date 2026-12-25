import MathProofs.CorrelationGapBlockGridSmall07
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small7:(featureMatrix Small7.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small7.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small7
theorem matrix_det_small8:(featureMatrix Small8.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small8.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small8
theorem matrix_det_small9:(featureMatrix Small9.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small9.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small9
theorem matrix_det_small10:(featureMatrix Small10.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small10.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small10
theorem matrix_det_small11:(featureMatrix Small11.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small11.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small11
end
end MathProofs.CorrelationGapBlockGridReduction
