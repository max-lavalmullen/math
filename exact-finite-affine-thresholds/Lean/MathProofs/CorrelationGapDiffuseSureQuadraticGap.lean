import MathProofs.CorrelationGapDiffuseSureRoot
import MathProofs.CorrelationGapDiffuseSureFiniteExpansion
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

def strongGap (l:ℝ):ℝ:=
  min (2*Xcrit l) (2*(5-l)*Bcrit l-3*(1-l))/16

theorem strong_gap_positive (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper):
    0 < strongGap l:=by
  obtain ⟨_,_,XP,_,_,_,_,_,_,CP⟩:=critical_properties l lo.le hi.le
  unfold strongGap
  exact div_pos (lt_min (by positivity) CP) (by norm_num)

theorem strong_gap_bound (l x d:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper)
    (root:objective l=0)(X:0≤x)(X1:x≤1)(D:0≤d)(D1:d≤1/2):
    D3 x d/R3 x d≤l-strongGap l*((x-Xcrit l)^2+(d-Bcrit l)^2):=by
  obtain ⟨XE,BE,XP,XL,BN,BL,_,_,LP,CP⟩:=critical_properties l lo.le hi.le
  let c:ℝ:=min (2*Xcrit l) (2*(5-l)*Bcrit l-3*(1-l))
  have C:0≤c:=le_of_lt (lt_min (by positivity) CP)
  have E:=separated_gap l (Xcrit l) (Bcrit l) x d XE BE
  change Dnum (Xcrit l) (Bcrit l)-l*Rnum (Xcrit l) (Bcrit l)=0 at root
  rw [root] at E
  have CX:c≤x+2*Xcrit l:= (min_le_left _ _).trans (by linarith)
  have CD:c≤(5-l)*(d+2*Bcrit l)-3*(1-l):=by
    have E:=min_le_right (2*Xcrit l) (2*(5-l)*Bcrit l-3*(1-l))
    have M:=mul_nonneg (sub_nonneg.mpr LP.le) D
    linarith only [E,M]
  have A:=mul_le_mul_of_nonneg_left CX (sq_nonneg (x-Xcrit l))
  have B:=mul_le_mul_of_nonneg_left CD (sq_nonneg (d-Bcrit l))
  have G:c*((x-Xcrit l)^2+(d-Bcrit l)^2)≤l*Rnum x d-Dnum x d:=by
    nlinarith only [A,B,E]
  have R:=denom_pos x d X X1 D D1
  have R16:Rnum x d≤16:=by
    have S:d^2≤1:=by nlinarith only [mul_nonneg D (sub_nonneg.mpr D1),D1]
    unfold Rnum
    linarith only [X,D1,S,show 0≤d^3 by positivity]
  have P:0≤c*((x-Xcrit l)^2+(d-Bcrit l)^2):=by positivity
  have J:=div_le_div_of_nonneg_left P R R16
  have Q:(c*((x-Xcrit l)^2+(d-Bcrit l)^2))/Rnum x d≤
    (l*Rnum x d-Dnum x d)/Rnum x d:=div_le_div_of_nonneg_right G R.le
  have H:(l*Rnum x d-Dnum x d)/Rnum x d=l-Dnum x d/Rnum x d:=by
    field_simp [ne_of_gt R]
  rw [H] at Q
  have F:(D3 x d)/(R3 x d)=Dnum x d/Rnum x d:=by
    unfold D3 R3 Dnum Rnum
    rw [div_div_div_cancel_right₀ (by norm_num: (6:ℝ)≠0)]
  rw [F]
  unfold strongGap
  change Dnum x d/Rnum x d≤l-c/16*((x-Xcrit l)^2+(d-Bcrit l)^2)
  nlinarith only [J,Q]

#print axioms strong_gap_positive
#print axioms strong_gap_bound
end
end MathProofs.DiffuseTwoSure
