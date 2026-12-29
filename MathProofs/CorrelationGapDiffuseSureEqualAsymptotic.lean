import MathProofs.CorrelationGapTwoSureAffineEqualFloor
import MathProofs.CorrelationGapDiffuseSurePerturbation
import MathProofs.CorrelationGapDiffuseSureOutsideGap
import MathProofs.CorrelationGapDiffuseSureMeshFinal
namespace MathProofs.DiffuseTwoSure
open Finset MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
variable {ι:Type*} [DecidableEq ι]

def equalLoss (S:Finset ι)(u v:ℝ):ℝ:=
  1-finiteRetention S (fun _:ι=>1) ((S.card:ℝ)*u) ((S.card:ℝ)*v)

theorem equal_loss_mesh (S:Finset ι)(K:0 < S.card)(u v:ℝ):
    |equalLoss S u v-lossRatio u v|≤2*Real.sqrt (1/(S.card:ℝ)):=by
  have KP:0 < (S.card:ℝ):=by exact_mod_cast K
  have M:=actual_scaled_mesh S (fun _:ι=>1) 1 ((S.card:ℝ)*u) ((S.card:ℝ)*v) (by norm_num)
      (fun _ _=>by norm_num) (by rw [total_one];exact KP)
  rw [total_one,mul_div_cancel_left₀ _ (ne_of_gt KP),mul_div_cancel_left₀ _ (ne_of_gt KP),
      diffuse_retention_identity] at M
  unfold equalLoss lossRatio
  rw [←abs_neg]
  convert M using 1 <;> ring

theorem equal_loss_main (S:Finset ι)(K:0 < S.card)(x d:ℝ)
    (X:0≤x)(X1:x≤1)(D:0≤d)(DX:x≤d)(DU:2*d+x≤1):
    let k:ℝ:=S.card
    equalLoss S (1-x) (1-x+d)=
      finiteDclosed k x d (fracPart (k*d)) (fracPart (2*k*d)) (fracPart (k*(1-x)))/
      finiteRclosed k x d (fracPart (k*d)):=by
  dsimp
  unfold equalLoss
  rw [finiteRetention_eq]
  let k:ℝ:=S.card
  have KP:0 < k:=by dsimp [k];exact_mod_cast K
  let u:=k*(1-x)
  let v:=u+k*d
  have V:k*(1-x+d)=v:=by unfold v u;ring
  change 1-subsetHidden S (fun _:ι=>1) u (k*(1-x+d))/
      subsetRevealed S (fun _:ι=>1) u (k*(1-x+d))=_
  rw [V]
  have A:=total_le_hidden S (fun _:ι=>1) u v
  rw [total_one] at A
  have R:0 < subsetRevealed S (fun _:ι=>1) u v:=
    KP.trans_le (A.trans (subsetRevealed_ge_hidden S _ u v))
  have E:1-subsetHidden S (fun _:ι=>1) u v/subsetRevealed S (fun _:ι=>1) u v=
      (subsetRevealed S (fun _:ι=>1) u v-subsetHidden S (fun _:ι=>1) u v)/
        subsetRevealed S (fun _:ι=>1) u v:=by field_simp [ne_of_gt R]
  rw [E]
  exact equal_main_floor_loss S x d X X1 D DX DU

theorem diffuse_main_loss_ratio (u v:ℝ)(U0:0≤u)(U1:u≤1)(V:1≤v)(D:v-u≤u/2):
    lossRatio u v=D3 (1-u) (v-u)/R3 (1-u) (v-u):=by
  have D1:v-u≤1:=by linarith
  rw [lossRatio,diffuse_reduced_loss_actual u v U0 U1 V D1,
      diffuse_revealed_reduced u v U0 U1 V D1,reducedLoss,if_pos D]
  have E:Rcurved u v=R3 (1-u) (v-u):=by unfold Rcurved R3;ring
  rw [E]
  rfl

theorem equal_loss_local (S:Finset ι)(K:0 < S.card)(l u v L:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0)
    (U0:0≤u)(UV:u≤v)(U1:u≤1)(V:1≤v)(D:v-u≤u/2)
    (L0:0≤L)
    (LC:|finiteCorrection (1-u) (v-u)-finiteCorrection (Xcrit l) (Bcrit l)|≤
      L*max |1-u-Xcrit l| |v-u-Bcrit l|):
    equalLoss S u v≤l+1/(S.card:ℝ)*finiteCorrection (Xcrit l) (Bcrit l)+
      (60200+L^2/(4*strongGap l))/(S.card:ℝ)^2:=by
  let x:=1-u
  let d:=v-u
  have X:0≤x:=by dsimp [x];linarith
  have X1:x≤1:=by dsimp [x];linarith
  have D0:0≤d:=by dsimp [d];linarith
  have D1:d≤1/2:=by dsimp [d];linarith
  have DX:x≤d:=by dsimp [x,d];linarith
  have DU:2*d+x≤1:=by dsimp [x,d];linarith
  let k:ℝ:=S.card
  have K1:1≤k:=by dsimp [k];exact_mod_cast K
  let a:=fracPart (k*d)
  let b:=fracPart (2*k*d)
  let c:=fracPart (k*(1-x))
  have AA:=frac_bounds (k*d) (by positivity)
  have BB:=frac_bounds (2*k*d) (by positivity)
  have CC:=frac_bounds (k*(1-x)) (mul_nonneg (by positivity) (sub_nonneg.mpr X1))
  have E:=equal_loss_main S K x d X X1 D0 DX DU
  have U':1-x=u:=by unfold x;ring
  have V':1-x+d=v:=by unfold x d;ring
  dsimp only at E
  conv at E => lhs; rw [V',U']
  rw [E]
  exact main_local_perturbation_bound l x d k a b c L lo hi root K1 X X1 D0 D1 AA.1 AA.2 BB.1 BB.2 CC.1 CC.2 L0 LC

theorem equal_loss_witness_expansion (S:Finset ι)(K:0 < S.card)(l:ℝ)
    (lo:lambdaLower < l)(hi:l < lambdaUpper)(root:objective l=0):
    |equalLoss S (1-Xcrit l) (1-Xcrit l+Bcrit l)-
      l-1/(S.card:ℝ)*finiteCorrection (Xcrit l) (Bcrit l)|≤60200/(S.card:ℝ)^2:=by
  obtain ⟨_,_,XP,X1,B0,B1,XB,DU,_,_⟩:=critical_properties l lo.le hi.le
  let k:ℝ:=S.card
  have K1:1≤k:=by dsimp [k];exact_mod_cast K
  let x:=Xcrit l
  let d:=Bcrit l
  let a:=fracPart (k*d)
  let b:=fracPart (2*k*d)
  let c:=fracPart (k*(1-x))
  have A:=frac_bounds (k*d) (by positivity)
  have B:=frac_bounds (2*k*d) (by positivity)
  have C:=frac_bounds (k*(1-x)) (mul_nonneg (by positivity) (sub_nonneg.mpr X1))
  have W:=equal_loss_main S K x d XP.le X1 B0 XB DU
  dsimp at W
  rw [W]
  have Q:=finite_uniform_second_order k x d a b c K1 XP.le X1 B0 (by linarith) A.1 A.2 B.1 B.2 C.1 C.2
  have E:D3 x d/R3 x d=l:=by
    have RP:0 < Rnum x d:=denom_pos x d XP.le X1 B0 B1
    change Dnum x d-l*Rnum x d=0 at root
    change (Dnum x d/6)/(Rnum x d/6)=l
    rw [div_div_div_cancel_right₀ (by norm_num: (6:ℝ)≠0)]
    exact (div_eq_iff (ne_of_gt RP)).2 (by linarith only [root])
  rw [E] at Q
  exact Q

#print axioms equal_loss_mesh
#print axioms equal_loss_main
#print axioms diffuse_main_loss_ratio
#print axioms equal_loss_local
#print axioms equal_loss_witness_expansion
end
end MathProofs.DiffuseTwoSure
