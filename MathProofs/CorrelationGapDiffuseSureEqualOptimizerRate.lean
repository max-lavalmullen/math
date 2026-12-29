import MathProofs.CorrelationGapDiffuseSureEqualAttainment
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

theorem quadratic_rate_bound (c L t r E:ℝ)(C:0 < c)(L0:0 ≤ L)(T:0 ≤ t)(R:0 ≤ r)(E0:0 ≤ E)
    (Q:c*r^2 ≤ L*t*r+E*t^2):
    r ≤ max (2*L/c) (Real.sqrt (2*E/c))*t:=by
  let q:=max (2*L/c) (Real.sqrt (2*E/c))
  have Q0:0 ≤ q:=le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  by_contra H
  have RQ:q*t < r:=lt_of_not_ge H
  have P:0 < r:=lt_of_le_of_lt (mul_nonneg Q0 T) RQ
  have A:2*L/c*t < r:=lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) T) RQ
  have B:Real.sqrt (2*E/c)*t < r:=lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) T) RQ
  have A':2*L*t < c*r:=by
    have X:=mul_lt_mul_of_pos_left A C
    have Y:c*(2*L/c*t)=2*L*t:=by field_simp [ne_of_gt C]
    rw [Y] at X
    exact X
  have A'':2*L*t*r < c*r^2:=by nlinarith only [mul_lt_mul_of_pos_right A' P]
  have S0:0 ≤ Real.sqrt (2*E/c)*t:=by positivity
  have S: (Real.sqrt (2*E/c))^2=2*E/c:=Real.sq_sqrt (by positivity)
  have B':(Real.sqrt (2*E/c)*t)^2 < r^2:=by gcongr
  have B'':2*E*t^2 < c*r^2:=by
    rw [mul_pow,S] at B'
    have X:=mul_lt_mul_of_pos_left B' C
    have Y:c*(2*E/c*t^2)=2*E*t^2:=by field_simp [ne_of_gt C]
    rw [Y] at X
    nlinarith only [X]
  linarith only [Q,A'',B'']

/-- Every panel attaining or exceeding the critical witness has its sure
values within order 1/k of the diffuse optimizer, not merely o(1). -/
theorem equal_optimizer_rate (l:ℝ)(lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0):
    ∃C ε:ℝ,0 ≤ C ∧ 0 < ε ∧
    ∀(S:Finset ι),0 < S.card→4*Real.sqrt (1/(S.card:ℝ)) < ε→
      ∀u v:ℝ,0 ≤ u→u ≤ v→
        equalLoss S (1-Xcrit l) (1-Xcrit l+Bcrit l) ≤ equalLoss S u v→
          max |1-u-Xcrit l| |v-u-Bcrit l| ≤ C/(S.card:ℝ):=by
  obtain ⟨_,_,XP,X1,B0,B1,_,_,_,_⟩:=critical_properties l lo.le hi.le
  have RP:0 < R3 (Xcrit l) (Bcrit l):=by
    have P:=denom_pos (Xcrit l) (Bcrit l) XP.le X1 B0 B1
    change 0 < Rnum (Xcrit l) (Bcrit l)/6
    positivity
  obtain ⟨L,δ,L0,DP,LC⟩:=finite_correction_local_lipschitz (Xcrit l) (Bcrit l) RP
  have GP:=strong_gap_positive l lo hi
  let C:ℝ:=max (2*L/strongGap l) (Real.sqrt (2*120400/strongGap l))
  let ε:ℝ:=min (outsideGap l) (strongGap l*δ^2)
  have E:0 < ε:=lt_min (outside_gap_positive l lo hi) (mul_pos GP (by positivity))
  have C0:0 ≤ C:=le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  refine ⟨C,ε,C0,E,?_⟩
  intro S K M u v U0 UV H
  obtain ⟨U1,V,D,near⟩:=equal_loss_localize S K l u v δ lo hi root U0 UV DP M H
  let x:=1-u
  let d:=v-u
  let k:ℝ:=S.card
  have K1:1 ≤ k:=by dsimp [k];exact_mod_cast K
  have X:0 ≤ x:=by dsimp [x];linarith
  have X1':x ≤ 1:=by dsimp [x];linarith
  have D0:0 ≤ d:=by dsimp [d];linarith
  have D1:d ≤ 1/2:=by dsimp [d];linarith
  have DX:x ≤ d:=by dsimp [x,d];linarith
  have DU:2*d+x ≤ 1:=by dsimp [x,d];linarith
  let a:=fracPart (k*d)
  let b:=fracPart (2*k*d)
  let c:=fracPart (k*(1-x))
  have A:=frac_bounds (k*d) (by positivity)
  have B:=frac_bounds (2*k*d) (by positivity)
  have C':=frac_bounds (k*(1-x)) (mul_nonneg (by positivity) (sub_nonneg.mpr X1'))
  have F:=equal_loss_main S K x d X X1' D0 DX DU
  have U':1-x=u:=by unfold x;ring
  have V':1-x+d=v:=by unfold x d;ring
  dsimp only at F
  conv at F => lhs; rw [V',U']
  have F1:= (abs_le.mp (finite_uniform_second_order k x d a b c K1 X X1' D0 (by linarith) A.1 A.2 B.1 B.2 C'.1 C'.2)).2
  rw [←F] at F1
  have F2:= (abs_le.mp (equal_loss_witness_expansion S K l lo hi root)).1
  have PP:=strong_gap_bound l x d lo hi root X X1' D0 D1
  let r:=max |x-Xcrit l| |d-Bcrit l|
  have R0:0 ≤ r:=le_trans (abs_nonneg _) (le_max_left _ _)
  have R2:r^2 ≤ (x-Xcrit l)^2+(d-Bcrit l)^2:=by
    unfold r
    rcases le_total |x-Xcrit l| |d-Bcrit l| with J|J
    · rw [max_eq_right J,sq_abs];nlinarith only [sq_nonneg (x-Xcrit l)]
    · rw [max_eq_left J,sq_abs];nlinarith only [sq_nonneg (d-Bcrit l)]
  have G:=mul_le_mul_of_nonneg_left R2 GP.le
  have A':finiteCorrection x d-finiteCorrection (Xcrit l) (Bcrit l) ≤ L*r:=(abs_le.mp (LC x d near)).2
  have T:0 ≤ 1/k:=by positivity
  have D':=mul_le_mul_of_nonneg_right A' T
  change -(60200/k^2) ≤ equalLoss S (1-Xcrit l) (1-Xcrit l+Bcrit l)-l-
    1/k*finiteCorrection (Xcrit l) (Bcrit l) at F2
  have E':120400*(1/k)^2=60200/k^2+60200/k^2:=by ring
  have J:strongGap l*r^2 ≤ L*(1/k)*r+120400*(1/k)^2:=by
    rw [E']
    nlinarith only [F1,F2,PP,G,D',H]
  have Q:=quadratic_rate_bound (strongGap l) L (1/k) r 120400 GP L0 T R0 (by norm_num) J
  change r ≤ C/k
  convert Q using 1 <;> ring

#print axioms quadratic_rate_bound
#print axioms equal_optimizer_rate
end
end MathProofs.DiffuseTwoSure
