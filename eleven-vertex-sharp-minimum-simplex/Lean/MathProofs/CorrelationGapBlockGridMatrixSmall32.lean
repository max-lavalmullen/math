import MathProofs.CorrelationGapBlockGridSmall32
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small32:(featureMatrix Small32.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small32.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small32
theorem matrix_det_small33:(featureMatrix Small33.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small33.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small33
theorem matrix_det_small34:(featureMatrix Small34.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small34.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small34
theorem matrix_det_small35:(featureMatrix Small35.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small35.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small35
theorem matrix_det_small36:(featureMatrix Small36.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small36.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small36
end
end MathProofs.CorrelationGapBlockGridReduction
