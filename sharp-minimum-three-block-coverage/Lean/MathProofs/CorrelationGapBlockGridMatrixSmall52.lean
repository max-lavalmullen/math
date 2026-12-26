import MathProofs.CorrelationGapBlockGridSmall52
import MathProofs.CorrelationGapBlockGridMatrix
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlock
noncomputable section
set_option maxHeartbeats 1500000
theorem matrix_det_small52:(featureMatrix Small52.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small52.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small52
theorem matrix_det_small53:(featureMatrix Small53.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small53.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small53
theorem matrix_det_small54:(featureMatrix Small54.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small54.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small54
theorem matrix_det_small55:(featureMatrix Small55.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small55.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small55
theorem matrix_det_small56:(featureMatrix Small56.counts).det≠0:=by
  simp [det4,featureMatrix,countRaw,Small56.counts,sum3,sq3,cross3,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num
#print axioms matrix_det_small56
end
end MathProofs.CorrelationGapBlockGridReduction
