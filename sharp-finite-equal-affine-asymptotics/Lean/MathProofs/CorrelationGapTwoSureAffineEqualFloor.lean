import MathProofs.CorrelationGapTwoSureAffineEqualClosedSums
import MathProofs.CorrelationGapDiffuseSureFiniteExpansion
namespace MathProofs.TwoSureAffineEnvelope
open MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

def fracPart (t:ℝ):ℝ:=t-(⌊t⌋₊:ℝ)

theorem frac_bounds (t:ℝ)(T:0≤t):0≤fracPart t ∧ fracPart t≤1:=by
  unfold fracPart
  constructor
  · linarith only [Nat.floor_le T]
  · linarith only [Nat.lt_floor_add_one t]

theorem floor_repr (t:ℝ):(⌊t⌋₊:ℝ)+fracPart t=t:=by unfold fracPart;ring

theorem triangular_above_closed (k:ℕ)(y:ℝ)(L:0≤y)(U:y≤1):
    triangularAbove k ((k:ℝ)*y)=Aclosed k y (fracPart ((k:ℝ)*y)):=by
  let t:ℝ:=(k:ℝ)*y
  have T:0≤t:=mul_nonneg (by positivity) L
  have K:t≤(k:ℝ):=by dsimp [t]; nlinarith only [mul_nonneg (show 0≤(k:ℝ) by positivity) (sub_nonneg.mpr U)]
  let r:ℕ:=⌊t⌋₊
  let n:ℕ:=k-r
  have R:r≤k:=Nat.floor_le_of_le K
  have RN:r+n=k:=Nat.add_sub_of_le R
  have A:=frac_bounds t T
  have E:=triangular_above_shift r n (fracPart t) A.1 A.2
  rw [RN,floor_repr] at E
  change triangularAbove k t=Aclosed k y (fracPart t)
  rw [E]
  have N:(n:ℝ)=(k:ℝ)*(1-y)+fracPart t:=by
    dsimp [n];rw [Nat.cast_sub R]
    unfold fracPart
    change (k:ℝ)-(r:ℝ)=(k:ℝ)*(1-y)+(t-(r:ℝ))
    dsimp [t];ring
  unfold Aclosed
  rw [N]

theorem half_above_closed (k:ℕ)(d:ℝ)(L:0≤d)(U:2*d≤1):
    halfAbove k ((k:ℝ)*d)=Bclosed k d (fracPart (2*(k:ℝ)*d)):=by
  let t:ℝ:=2*(k:ℝ)*d
  have T:0≤t:=by dsimp [t];positivity
  have K:t≤(k:ℝ):=by dsimp [t]; nlinarith only [mul_nonneg (show 0≤(k:ℝ) by positivity) (sub_nonneg.mpr U)]
  let r:ℕ:=⌊t⌋₊
  let n:ℕ:=k-r
  have R:r≤k:=Nat.floor_le_of_le K
  have RN:r+n=k:=Nat.add_sub_of_le R
  have A:=frac_bounds t T
  have E:=half_above_shift r n (fracPart t) A.1 A.2
  rw [RN,floor_repr] at E
  have TD:t/2=(k:ℝ)*d:=by dsimp [t];ring
  rw [TD] at E
  change halfAbove k ((k:ℝ)*d)=Bclosed k d (fracPart t)
  rw [E]
  have P:(r:ℝ)=2*(k:ℝ)*d-fracPart t:=by
    unfold fracPart
    change (r:ℝ)=2*(k:ℝ)*d-(t-(r:ℝ));dsimp [t];ring
  have N:(n:ℝ)=(k:ℝ)-(r:ℝ):=by dsimp [n];exact Nat.cast_sub R
  unfold Bclosed
  rw [← P,N]
  ring

variable {ι:Type*} [DecidableEq ι]

theorem equal_main_floor_loss (S:Finset ι)(x d:ℝ)
    (X:0≤x)(X1:x≤1)(D:0≤d)(DX:x≤d)(DU:2*d+x≤1):
    let k:ℝ:=S.card
    let u:=k*(1-x)
    let v:=u+k*d
    (subsetRevealed S (fun _:ι=>1) u v-subsetHidden S (fun _:ι=>1) u v)/
      subsetRevealed S (fun _:ι=>1) u v=
     finiteDclosed k x d (fracPart (k*d)) (fracPart (2*k*d)) (fracPart (k*(1-x)))/
     finiteRclosed k x d (fracPart (k*d)):=by
  dsimp
  let k:ℝ:=S.card
  let u:=k*(1-x)
  let v:=u+k*d
  have K:0≤k:=by dsimp [k];positivity
  have UV:u≤v:=by dsimp [v];linarith only [mul_nonneg K D]
  have V:k≤v:=by dsimp [v,u];nlinarith only [mul_nonneg K (sub_nonneg.mpr DX)]
  have B:v-u≤u/2:=by dsimp [v,u];nlinarith only [mul_nonneg K (sub_nonneg.mpr DU)]
  change (subsetRevealed S (fun _:ι=>1) u v-subsetHidden S (fun _:ι=>1) u v)/
    subsetRevealed S (fun _:ι=>1) u v=_
  rw [equal_main_loss S u v UV V B]
  have E:v-u=k*d:=by unfold v;ring
  rw [E]
  change (triangularAbove S.card ((S.card:ℝ)*d)-halfAbove S.card ((S.card:ℝ)*d)-triangularAbove S.card ((S.card:ℝ)*(1-x))) /_ =_
  rw [triangular_above_closed S.card d D (by linarith),half_above_closed S.card d D (by linarith),
      triangular_above_closed S.card (1-x) (by linarith) (by linarith)]
  unfold finiteDclosed finiteRclosed countNorm
  congr 1
  dsimp [v,u,k];ring
#print axioms frac_bounds
#print axioms triangular_above_closed
#print axioms half_above_closed
#print axioms equal_main_floor_loss
end
end MathProofs.TwoSureAffineEnvelope
