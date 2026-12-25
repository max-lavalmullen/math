import MathProofs.CorrelationGapBlockGridSmall67
namespace MathProofs.CorrelationGapBlockGridReduction
open MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeLattice
open MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
theorem old_value_71:finiteExactValue 71=(5903711180:ℝ)/8372803581:=by
  norm_num [finiteExactValue,exactValue,periodT,periodSize,periodR,periodDelta,periodOffset,
    k,s,g,h,k0,kg,kh,s0,sg,sh,B0,Bg,Bh,A0,Ag,Ah,determinant,a,sqA,crossA,
    q3,Q,product3,sq3,cross3,lowOffset,highOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem old_rule_fails_71:finiteExactValue 71 < threeOpt 71:=by
  rw [old_value_71,Small71.optimum]
  norm_num
#print axioms old_rule_fails_71
end
end MathProofs.CorrelationGapBlockGridReduction
