import MathProofs.CorrelationGapTwoSureAffineEqualGrid
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0

def countTri (n:ℕ):ℝ:=(n:ℝ)*((n:ℝ)+1)/2

theorem triangular_step_inside (k p:ℕ)(P:p ≤ k)(a b:ℝ)
    (A:0 ≤ a)(A1:a ≤ 1)(B:0 ≤ b)(B1:b ≤ 1):
    triangularAbove k ((p:ℝ)+b)-triangularAbove k ((p:ℝ)+a)=
      (a-b)*countTri (k-p):=by
  have N:p+(k-p)=k:=Nat.add_sub_of_le P
  have X:=triangular_above_shift p (k-p) a A A1
  have Y:=triangular_above_shift p (k-p) b B B1
  rw [N] at X Y
  unfold countTri
  linarith only [X,Y]

theorem grid_lower_increment (k p:ℕ)(P:p ≤ k)(r D:ℝ):
    gridObjective k r ((p:ℝ)+1) D-gridObjective k r p D=
      countTri (k-p)-r*countNorm k:=by
  have H:=triangular_step_inside k p P 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [add_zero,zero_sub,neg_mul,one_mul] at H
  unfold gridObjective
  linarith only [H]

theorem weighted_half_step (k q:ℕ)(Q:q ≤ k):
    halfAbove k (((q:ℝ)+1)/2)-halfAbove k ((q:ℝ)/2)=
      -(countNorm k-((q:ℝ)+1)*((q:ℝ)+2))/4:=by
  have N:q+(k-q)=k:=Nat.add_sub_of_le Q
  have X:=half_above_shift q (k-q) 0 (by norm_num) (by norm_num)
  have Y:=half_above_shift q (k-q) 1 (by norm_num) (by norm_num)
  rw [N] at X Y
  simp only [add_zero] at X
  have K:((k-q:ℕ):ℝ)=(k:ℝ)-(q:ℝ):=Nat.cast_sub Q
  rw [K] at X Y
  unfold countNorm
  nlinarith only [X,Y]

theorem triangular_half_step (k q:ℕ)(Q:q/2 ≤ k):
    triangularAbove k (((q:ℝ)+1)/2)-triangularAbove k ((q:ℝ)/2)=
      -countTri (k-q/2)/2:=by
  let p:ℕ:=q/2
  have E:q=2*p+q%2:=by dsimp [p];omega
  have P:p ≤ k:=Q
  have M:q%2=0 ∨ q%2=1:=by omega
  rcases M with J|J
  · have EQ:q=2*p:=by omega
    have A:(q:ℝ)=2*(p:ℝ):=by exact_mod_cast EQ
    rw [A]
    have X:=triangular_step_inside k p P 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have E1:((2*(p:ℝ)+1)/2)=(p:ℝ)+1/2:=by ring
    have E2:2*(p:ℝ)/2=(p:ℝ)+0:=by ring
    rw [E1,E2]
    rw [X]
    change (0-1/2)*countTri (k-p)=-countTri (k-p)/2
    ring
  · have EQ:q=2*p+1:=by omega
    have A:(q:ℝ)=2*(p:ℝ)+1:=by exact_mod_cast EQ
    rw [A]
    have X:=triangular_step_inside k p P (1/2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have E1:((2*(p:ℝ)+1+1)/2)=(p:ℝ)+1:=by ring
    have E2:(2*(p:ℝ)+1)/2=(p:ℝ)+1/2:=by ring
    rw [E1,E2,X]
    change (1/2-1)*countTri (k-p)=-countTri (k-p)/2
    ring

theorem grid_gap_increment (k q:ℕ)(Q:q ≤ k)(r U:ℝ):
    gridObjective k r U (((q:ℝ)+1)/2)-gridObjective k r U ((q:ℝ)/2)=
      ((1/2-r)*countNorm k-((q:ℝ)+1)*((q:ℝ)+2)/2-
        (1-r)*countTri (k-q/2))/2:=by
  have P:q/2 ≤ k:=by omega
  have A:=triangular_half_step k q P
  have B:=weighted_half_step k q Q
  unfold gridObjective
  nlinarith only [A,B,congrArg (fun x:ℝ=>(1-r)*x) A]

#print axioms triangular_step_inside
#print axioms grid_lower_increment
#print axioms weighted_half_step
#print axioms triangular_half_step
#print axioms grid_gap_increment
end
end MathProofs.TwoSureAffineEnvelope
