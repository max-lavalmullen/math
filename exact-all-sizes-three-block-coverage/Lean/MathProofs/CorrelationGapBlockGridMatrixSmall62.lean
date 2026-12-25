import MathProofs.CorrelationGapBlockGridSmall62
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small62:(featureMatrix Small62.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small62.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small62
theorem matrix_det_small63:(featureMatrix Small63.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small63.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small63
theorem matrix_det_small64:(featureMatrix Small64.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small64.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small64
theorem matrix_det_small65:(featureMatrix Small65.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small65.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small65
theorem matrix_det_small66:(featureMatrix Small66.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small66.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small66
end
end MathProofs.CorrelationGapBlockGridReduction
