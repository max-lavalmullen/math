import MathProofs.CorrelationGapBlockGridOpt01
namespace MathProofs.CorrelationGapBlockGridReduction.Case01
open MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeLattice
open MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
set_option maxHeartbeats 3000000
theorem old_det (n:ℕ):
    determinant (periodR 1) (periodT 1 (n+3)) (periodDelta 1)=
    -(coeff n).e/(size n:ℝ)^4:=by
  simp [determinant,Bg,Bh,Ag,Ah,kg,kh,sg,sh,a,sqA,crossA,periodR,periodT,periodSize,periodDelta,periodOffset,
    sq3,cross3,lowOffset,highOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,coeff,size]
  push_cast
  have P:(85+21*(n:ℝ))≠0:=by positivity
  field_simp [P]
  ring
theorem prior_value (n:ℕ):exactValue 1 (n+3)=exactGridValue (size n) (coeff n):=by
  have P:(size n:ℝ)≠0:=by unfold size;positivity
  have E:(coeff n).e≠0:=(cert n).epos.ne'
  have H:=old_det n
  unfold exactValue exactGridValue k g h
  rw [H]
  simp only [div_div_eq_mul_div]
  simp [B0,Bg,Bh,A0,Ag,Ah,k0,kg,kh,s0,sg,sh,a,sqA,crossA,periodR,periodT,periodSize,periodDelta,periodOffset,
    q3,Q,product3,sq3,cross3,lowOffset,highOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  push_cast
  have P':(85+21*(n:ℝ))≠0:=by positivity
  field_simp [P,P',E]
  simp [size,coeff]
  push_cast
  ring
#print axioms prior_value
end
end MathProofs.CorrelationGapBlockGridReduction.Case01
