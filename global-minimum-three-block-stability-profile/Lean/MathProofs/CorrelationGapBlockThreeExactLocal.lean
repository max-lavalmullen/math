import MathProofs.CorrelationGapBlockThreeExactContinuity
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
noncomputable section
set_option maxHeartbeats 1500000

def dualPoly (s g h:ℝ)(x y z:ℝ):ℝ:=s*(x+y+z)+g*(x^2+y^2+z^2)+h*(x*y+y*z+z*x)

theorem dualPoly_lipschitz (s g h x y z u v w:ℝ)
    (hs:|s|≤1)(hg:|g|≤1)(hh:|h|≤1)
    (hx:|x|≤1)(hy:|y|≤1)(hz:|z|≤1)(hu:|u|≤1)(hv:|v|≤1)(hw:|w|≤1):
    |dualPoly s g h x y z-dualPoly s g h u v w|≤5*(|x-u|+|y-v|+|z-w|):=by
  let D:=|x-u|+|y-v|+|z-w|
  let L:ℝ:=(x-u)+(y-v)+(z-w)
  let Q:ℝ:=(x^2-u^2)+(y^2-v^2)+(z^2-w^2)
  let X:ℝ:=(x*y-u*v)+(y*z-v*w)+(z*x-w*u)
  have Lb:|L|≤D:=abs_three_sum _ _ _
  have Qb:|Q|≤2*D:=by
    have H:=abs_three_sum (x^2-u^2) (y^2-v^2) (z^2-w^2)
    have A:=abs_square_diff x u hx hu
    have B:=abs_square_diff y v hy hv
    have C:=abs_square_diff z w hz hw
    dsimp [Q,D]
    linarith
  have Xb:|X|≤2*D:=by
    have H:=abs_three_sum (x*y-u*v) (y*z-v*w) (z*x-w*u)
    have A:=abs_cross_diff x y u v hx hv
    have B:=abs_cross_diff y z v w hy hw
    have C:=abs_cross_diff z x w u hz hu
    dsimp [X,D]
    linarith
  rw [show dualPoly s g h x y z-dualPoly s g h u v w=s*L+g*Q+h*X by
    unfold dualPoly L Q X;ring]
  calc
    _≤|s*L|+|g*Q|+|h*X|:=abs_three_sum _ _ _
    _=|s| * |L| + |g| * |Q| + |h| * |X|:=by simp_rw [abs_mul]
    _≤_:=by
      have A:=mul_le_mul_of_nonneg_right hs (abs_nonneg L)
      have B:=mul_le_mul_of_nonneg_right hg (abs_nonneg Q)
      have C:=mul_le_mul_of_nonneg_right hh (abs_nonneg X)
      change |s| * |L| + |g| * |Q| + |h| * |X|≤5*D
      linarith only [A,B,C,Lb,Qb,Xb]

theorem active_inward (u v w:ℝ)
    (hu0:-(1/100:ℝ)≤u)(hu1:u≤1/100)(hv0:0≤v)(hv1:v≤1/100)(hw0:0≤w)(hw1:w≤1/100):
    (1/20)*(v+w)≤P (11/21+u) (-(1/3)+v) (-(1/3)+w)-P (11/21+u) (-(1/3)) (-(1/3)):=by
  have UV:=mul_nonneg (show 0≤u+1/100 by linarith) hv0
  have UW:=mul_nonneg (show 0≤u+1/100 by linarith) hw0
  have VW:=mul_nonneg hv0 (show 0≤1/100-w by linarith)
  have UVW:=mul_nonneg (show 0≤1/100-u by linarith) (mul_nonneg hv0 hw0)
  unfold P
  nlinarith only [UV,UW,VW,UVW,sq_nonneg v,sq_nonneg w,hv0,hw0]

theorem full_inward (u v w:ℝ)
    (hu0:0≤u)(hu1:u≤1/100)(hv0:0≤v)(hv1:v≤1/100)(hw0:0≤w)(hw1:w≤1/100):
    (1/20)*(u+v+w)≤P (2/3-u) (2/3-v) (2/3-w)-P (2/3) (2/3) (2/3):=by
  have UV:=mul_nonneg hu0 (show 0≤1/100-v by linarith)
  have VW:=mul_nonneg hv0 (show 0≤1/100-w by linarith)
  have WU:=mul_nonneg hw0 (show 0≤1/100-u by linarith)
  have UVW:=mul_nonneg (mul_nonneg hu0 hv0) hw0
  unfold P
  nlinarith only [UV,VW,WU,UVW,sq_nonneg u,sq_nonneg v,sq_nonneg w,hu0,hv0,hw0]

theorem residual_vec (r:Fin 3)(t δ x y z:ℝ):
    residual r t δ ![x,y,z]=P x y z-t^2*k r t δ-t*dualPoly (s r t δ) (g r t δ) (h r t δ) x y z:=by
  unfold residual p3 sum3 sq3 cross3 dualPoly
  simp [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  ring

theorem near_active_residual (r:Fin 3)(t δ u v w:ℝ)
    (ht:0≤t)(ht1:t≤1/100)
    (hs:|s r t δ|≤1)(hg:|g r t δ|≤1)(hh:|h r t δ|≤1)
    (hu0:-(1/100:ℝ)≤u)(hu1:u≤1/100)(hv0:0≤v)(hv1:v≤1/100)(hw0:0≤w)(hw1:w≤1/100):
    residual r t δ ![11/21+u,-(1/3),-(1/3)]≤
      residual r t δ ![11/21+u,-(1/3)+v,-(1/3)+w]:=by
  have X:|11/21+u|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have Y:|-(1/3)+v|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have Z:|-(1/3)+w|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have U:|-(1/3:ℝ)|≤1:=abs_le.mpr ⟨by norm_num,by norm_num⟩
  have L:=dualPoly_lipschitz _ _ _ _ _ _ _ _ _ hs hg hh X Y Z X U U
  rw [show 11/21+u-(11/21+u)=0 by ring,show -(1/3)+v-(-(1/3))=v by ring,
      show -(1/3)+w-(-(1/3))=w by ring,abs_zero,abs_of_nonneg hv0,abs_of_nonneg hw0,zero_add] at L
  have E:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans L) ht
  have B:=mul_nonneg (show 0≤1/100-t by linarith) (show 0≤v+w by linarith)
  have A:=active_inward u v w hu0 hu1 hv0 hv1 hw0 hw1
  rw [residual_vec,residual_vec]
  nlinarith only [E,B,A]

theorem near_full_residual (r:Fin 3)(t δ u v w:ℝ)
    (ht:0≤t)(ht1:t≤1/100)
    (hs:|s r t δ|≤1)(hg:|g r t δ|≤1)(hh:|h r t δ|≤1)
    (hu0:0≤u)(hu1:u≤1/100)(hv0:0≤v)(hv1:v≤1/100)(hw0:0≤w)(hw1:w≤1/100):
    residual r t δ ![2/3,2/3,2/3]≤residual r t δ ![2/3-u,2/3-v,2/3-w]:=by
  have X:|2/3-u|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have Y:|2/3-v|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have Z:|2/3-w|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have U:|(2/3:ℝ)|≤1:=abs_le.mpr ⟨by norm_num,by norm_num⟩
  have L:=dualPoly_lipschitz _ _ _ _ _ _ _ _ _ hs hg hh X Y Z U U U
  rw [show 2/3-u-2/3= -u by ring,show 2/3-v-2/3= -v by ring,show 2/3-w-2/3= -w by ring,
    abs_neg,abs_neg,abs_neg,abs_of_nonneg hu0,abs_of_nonneg hv0,abs_of_nonneg hw0] at L
  have E:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans L) ht
  have B:=mul_nonneg (show 0≤1/100-t by linarith) (show 0≤u+v+w by linarith)
  have A:=full_inward u v w hu0 hu1 hv0 hv1 hw0 hw1
  rw [residual_vec,residual_vec]
  nlinarith only [E,B,A]

#print axioms near_active_residual
#print axioms near_full_residual
end
end MathProofs.CorrelationGapBlockThreeExactDual
