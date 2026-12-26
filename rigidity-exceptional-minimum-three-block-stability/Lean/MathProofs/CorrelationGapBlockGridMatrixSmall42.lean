import MathProofs.CorrelationGapBlockGridSmall42
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small42:(featureMatrix Small42.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small42.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small42
theorem matrix_det_small43:(featureMatrix Small43.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small43.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small43
theorem matrix_det_small44:(featureMatrix Small44.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small44.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small44
theorem matrix_det_small45:(featureMatrix Small45.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small45.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small45
theorem matrix_det_small46:(featureMatrix Small46.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small46.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small46
end
end MathProofs.CorrelationGapBlockGridReduction
