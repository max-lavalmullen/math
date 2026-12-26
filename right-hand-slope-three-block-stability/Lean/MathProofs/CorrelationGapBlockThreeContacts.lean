import MathProofs.CorrelationGapBlockThreeSharp
namespace MathProofs.CorrelationGapBlockThreeSharp
noncomputable section
set_option maxHeartbeats 1500000

def Contacts (x y z:ℝ):Prop:=
    (x=0 ∧ y=0 ∧ z=0) ∨ (x=2/3 ∧ y=2/3 ∧ z=2/3) ∨
    (x=11/21 ∧ y= -(1/3) ∧ z= -(1/3)) ∨
    (y=11/21 ∧ x= -(1/3) ∧ z= -(1/3)) ∨
    (z=11/21 ∧ x= -(1/3) ∧ y= -(1/3))

theorem diagonal_zero (t z:ℝ)(ht0:-(1/3:ℝ)≤t)(ht1:t≤2/3)
    (hz:z≤2/3)(H:P t t z=0):
    (t=0 ∧ z=0) ∨ (t= -(1/3) ∧ z=11/21) ∨ (t=2/3 ∧ z=2/3):=by
  by_cases h:t≤50/81
  · have K:0≤(3*t+1)*(50-81*t):=mul_nonneg (by linarith) (by linarith)
    have W:=mul_nonneg (sq_nonneg t) K
    have Q:=sq_nonneg ((49/162)*z+(23/162)*t-t^2)
    have HZ:((49/162)*z+(23/162)*t-t^2)^2=0:=by
      unfold P at H
      nlinarith only [H,W,Q]
    have HZ':(49/162)*z+(23/162)*t-t^2=0:=by
      exact pow_eq_zero HZ
    have Ht:t^2*((3*t+1)*(50-81*t))=0:=by
      unfold P at H
      nlinarith only [H,W,Q]
    rcases mul_eq_zero.mp Ht with T|T
    · have T':t=0:=pow_eq_zero T
      subst t
      left
      exact ⟨rfl,by linarith⟩
    · rcases mul_eq_zero.mp T with T|T
      · have T':t= -(1/3):=by linarith
        subst t
        right;left
        exact ⟨rfl,by norm_num at HZ';linarith⟩
      · have T':t=50/81:=by linarith
        subst t
        exfalso
        norm_num at HZ'
        linarith
  · have h':(50/81:ℝ)≤t:=le_of_lt (lt_of_not_ge h)
    have K:=mul_nonneg (show 0≤t-50/81 by linarith) (show 0≤t+50/81-23/162 by linarith)
    have J:0<t^2-(23/162)*t-(49/324)*(z+2/3):=by nlinarith only [K,hz]
    have Jn:=mul_nonneg (sub_nonneg.mpr hz) J.le
    have L:=mul_nonneg (show 0≤2-3*t by linarith) (show 0≤285*t+98 by linarith)
    have V:(2-3*t)*(285*t+98)=0:=by
      unfold P at H
      nlinarith only [H,Jn,L]
    have T:t=2/3:=by
      rcases mul_eq_zero.mp V with G|G <;> linarith
    have Z:(2/3-z)*(t^2-(23/162)*t-(49/324)*(z+2/3))=0:=by
      unfold P at H
      nlinarith only [H,Jn,L]
    have Z':z=2/3:=by
      rcases mul_eq_zero.mp Z with G|G <;> linarith
    exact Or.inr (Or.inr ⟨T,Z'⟩)

theorem contact_from_average (x y z:ℝ)
    (hx0:-(1/3:ℝ)≤x)(hx1:x≤2/3)(hy0:-(1/3:ℝ)≤y)(hy1:y≤2/3)
    (hz0:-(25/108:ℝ)≤z)(hz1:z≤2/3)(H:P x y z=0):
    Contacts x y z:=by
  let t:ℝ:=(x+y)/2
  have E:0≤P t t z:=diagonal_nonneg t z (by dsimp [t];linarith) (by dsimp [t];linarith) hz1
  have K:=mul_nonneg (show 0≤z+25/108 by linarith) (sq_nonneg (x-y))
  have D:P x y z-P t t z=(z+25/108)*(x-y)^2/4:=by unfold P t;ring
  have T:P t t z=0:=by linarith only [H,E,K,D]
  obtain C|C|C:=diagonal_zero t z (by dsimp [t];linarith) (by dsimp [t];linarith) hz1 T
  all_goals
    have pos:0<z+25/108:=by rw [C.2];norm_num
    have Z:(z+25/108)*(x-y)^2=0:=by linarith only [H,T,D]
    have xy:x=y:=by
      have W:= (mul_eq_zero.mp Z).resolve_left pos.ne'
      exact sub_eq_zero.mp (pow_eq_zero W)
    have xt:x=t:=by dsimp [t];linarith
    have yt:y=t:=by dsimp [t];linarith
    unfold Contacts
    rw [xt,yt,C.1,C.2]
    norm_num

theorem cubic_zero_contacts (x y z:ℝ)
    (hx0:-(1/3:ℝ)≤x)(hx1:x≤2/3)(hy0:-(1/3:ℝ)≤y)(hy1:y≤2/3)
    (hz0:-(1/3:ℝ)≤z)(hz1:z≤2/3):
    P x y z=0 ↔ Contacts x y z:=by
  constructor
  · intro H
    by_cases hz:-(25/108:ℝ)≤z
    · exact contact_from_average x y z hx0 hx1 hy0 hy1 hz hz1 H
    by_cases hy:-(25/108:ℝ)≤y
    · have K:P x z y=0:=by unfold P at H ⊢;nlinarith only [H]
      have C:=contact_from_average x z y hx0 hx1 hz0 hz1 hy hy1 K
      unfold Contacts at C ⊢
      tauto
    by_cases hx:-(25/108:ℝ)≤x
    · have K:P y z x=0:=by unfold P at H ⊢;nlinarith only [H]
      have C:=contact_from_average y z x hy0 hy1 hz0 hz1 hx hx1 K
      unfold Contacts at C ⊢
      tauto
    · have X:x<0:=by linarith
      have Y:y<0:=by linarith
      have Z:z<0:=by linarith
      have XY:=mul_pos_of_neg_of_neg X Y
      have YZ:=mul_pos_of_neg_of_neg Y Z
      have ZX:=mul_pos_of_neg_of_neg Z X
      have XYZ:=mul_neg_of_pos_of_neg XY Z
      unfold P at H
      exfalso
      nlinarith only [XY,YZ,ZX,XYZ,sq_nonneg x,sq_nonneg y,sq_nonneg z,H]
  · intro H
    rcases H with H|H|H|H|H <;> rcases H with ⟨H1,H2,H3⟩ <;>
      rw [H1,H2,H3] <;> norm_num [P]

#print axioms cubic_zero_contacts
end
end MathProofs.CorrelationGapBlockThreeSharp
