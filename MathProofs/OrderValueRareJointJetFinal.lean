import MathProofs.OrderValueRareJointHiddenJet
import MathProofs.OrderValueRareJointRevealedJet
import MathProofs.OrderValueJointEpigraph
import Mathlib.Analysis.Convex.Slope
namespace OrderValue
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false

theorem fourth_joint_rare_right_gap
    (g:ℝ→ℝ)(cg:Continuous g)(gz:g 0=1)
    (ga:Antitone g)(gp:∀ t,0≤t→0≤g t)
    (gc:ConvexOn ℝ (univ:Set ℝ) g)
    (da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    ∃ d:ℝ,(27-2*s)/321≤d ∧
      Tendsto (fun e=>(h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
        -(267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e))/e)
        (𝓝[>] (0:ℝ)) (𝓝 d):=by
  let s:=Real.sqrt (102:ℝ)
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sl:(10099504938:ℝ)/10^9≤s:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤(10099504938:ℝ)/10^9-s by linarith)]
  have su:s≤(10099504939:ℝ)/10^9:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-(10099504939:ℝ)/10^9 by linarith)]

  let g3:ℝ:=g (((24:ℝ)/7)+((-2:ℝ)/7)*s)
  have hg3:g3=g (((24:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let g1:ℝ:=g (((-5:ℝ)/7)+((1:ℝ)/7)*s)
  have hg1:g1=g (((-5:ℝ)/7)+((1:ℝ)/7)*s):=rfl
  let g0:ℝ:=g (1:ℝ)
  have hg0:g0=g (1:ℝ):=rfl
  let g2:ℝ:=g (((317:ℝ)/77)+((-47:ℝ)/154)*s)
  have hg2:g2=g (((317:ℝ)/77)+((-47:ℝ)/154)*s):=rfl
  let g6:ℝ:=g (((557:ℝ)/77)+((-47:ℝ)/77)*s)
  have hg6:g6=g (((557:ℝ)/77)+((-47:ℝ)/77)*s):=rfl
  let g4:ℝ:=g (((19:ℝ)/7)+((-1:ℝ)/7)*s)
  have hg4:g4=g (((19:ℝ)/7)+((-1:ℝ)/7)*s):=rfl
  let g5:ℝ:=g (((289:ℝ)/77)+((-113:ℝ)/462)*s)
  have hg5:g5=g (((289:ℝ)/77)+((-113:ℝ)/462)*s):=rfl
  let g7:ℝ:=g (((31:ℝ)/7)+((-2:ℝ)/7)*s)
  have hg7:g7=g (((31:ℝ)/7)+((-2:ℝ)/7)*s):=rfl
  let g8:ℝ:=g (((821:ℝ)/77)+((-69:ℝ)/77)*s)
  have hg8:g8=g (((821:ℝ)/77)+((-69:ℝ)/77)*s):=rfl
  let z0:ℝ:=max (dc) (((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4)
  have hz0:z0=max (dc) (((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4):=rfl
  let z1:ℝ:=max (dl) (((1:ℝ)/2)+da+((1:ℝ)/2)*g3)
  have hz1:z1=max (dl) (((1:ℝ)/2)+da+((1:ℝ)/2)*g3):=rfl
  let z2:ℝ:=max (dl) (da)
  have hz2:z2=max (dl) (da):=rfl
  let z3:ℝ:=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2)
  have hz3:z3=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2):=rfl
  let z4:ℝ:=max (dc) (((1:ℝ)/2)*da)
  have hz4:z4=max (dc) (((1:ℝ)/2)*da):=rfl
  let z5:ℝ:=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2)
  have hz5:z5=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=rfl
  let z6:ℝ:=max (dl) ((1:ℝ)+da)
  have hz6:z6=max (dl) ((1:ℝ)+da):=rfl
  let z7:ℝ:=max (dl) (da+g3)
  have hz7:z7=max (dl) (da+g3):=rfl
  have C3:0≤(g0+(-g2)):=by
    have K:=ga (show (1:ℝ)≤(((317:ℝ)/77)+((-47:ℝ)/154)*s) by linarith only [sl,su])
    change g2≤g0 at K
    linarith only [K]
  have C7:0≤(g5+(-g7)):=by
    have K:=ga (show (((289:ℝ)/77)+((-113:ℝ)/462)*s)≤(((31:ℝ)/7)+((-2:ℝ)/7)*s) by linarith only [sl,su])
    change g7≤g5 at K
    linarith only [K]
  have C8:0≤(g7+(-g8)):=by
    have K:=ga (show (((31:ℝ)/7)+((-2:ℝ)/7)*s)≤(((821:ℝ)/77)+((-69:ℝ)/77)*s) by linarith only [sl,su])
    change g8≤g7 at K
    linarith only [K]
  have C9:0≤(g8):=by
    exact gp _ (by linarith only [sl,su])
  have C11:0≤(((2:ℝ)+((1:ℝ)/6)*s)*g0+(((-51:ℝ)/11)+((-29:ℝ)/66)*s)*g1+(((29:ℝ)/11)+((3:ℝ)/11)*s)*g3):=by
    have h01:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((24:ℝ)/7)+((-2:ℝ)/7)*s)) (mem_univ (1:ℝ)) h01 h12
    change (g1-g3)/((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))≤(g0-g1)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s)) at K
    have i1:((((-5:ℝ)/7)+((1:ℝ)/7)*s)-(((24:ℝ)/7)+((-2:ℝ)/7)*s))⁻¹=(((29:ℝ)/11)+((3:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C12:0≤((((-182:ℝ)/11)+((-35:ℝ)/22)*s)*g0+((2:ℝ)+((1:ℝ)/6)*s)*g1+(((160:ℝ)/11)+((47:ℝ)/33)*s)*g2):=by
    have h01:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by linarith only [sl,su]
    have h12:(1:ℝ)<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((-5:ℝ)/7)+((1:ℝ)/7)*s)) (mem_univ (((317:ℝ)/77)+((-47:ℝ)/154)*s)) h01 h12
    change (g0-g1)/((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))≤(g2-g0)/((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ)) at K
    have i1:((1:ℝ)-(((-5:ℝ)/7)+((1:ℝ)/7)*s))⁻¹=((2:ℝ)+((1:ℝ)/6)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C13:0≤((((160:ℝ)/11)+((47:ℝ)/33)*s)*g0+(((-320:ℝ)/11)+((-94:ℝ)/33)*s)*g2+(((160:ℝ)/11)+((47:ℝ)/33)*s)*g6):=by
    have h01:(1:ℝ)<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
    have h12:(((317:ℝ)/77)+((-47:ℝ)/154)*s)<(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (1:ℝ)) (mem_univ (((557:ℝ)/77)+((-47:ℝ)/77)*s)) h01 h12
    change (g2-g0)/((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))≤(g6-g2)/((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s)) at K
    have i1:((((317:ℝ)/77)+((-47:ℝ)/154)*s)-(1:ℝ))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C14:0≤((((160:ℝ)/11)+((47:ℝ)/33)*s)*g2+(((29:ℝ)/12)+((1:ℝ)/4)*s)*g4+(((-2239:ℝ)/132)+((-221:ℝ)/132)*s)*g6):=by
    have h01:(((317:ℝ)/77)+((-47:ℝ)/154)*s)<(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by linarith only [sl,su]
    have h12:(((557:ℝ)/77)+((-47:ℝ)/77)*s)<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((317:ℝ)/77)+((-47:ℝ)/154)*s)) (mem_univ (((19:ℝ)/7)+((-1:ℝ)/7)*s)) h01 h12
    change (g6-g2)/((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s))≤(g4-g6)/((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s)) at K
    have i1:((((557:ℝ)/77)+((-47:ℝ)/77)*s)-(((317:ℝ)/77)+((-47:ℝ)/154)*s))⁻¹=(((160:ℝ)/11)+((47:ℝ)/33)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s))⁻¹=(((29:ℝ)/12)+((1:ℝ)/4)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C15:0≤((((-6079:ℝ)/132)+((-199:ℝ)/44)*s)*g4+(((480:ℝ)/11)+((47:ℝ)/11)*s)*g5+(((29:ℝ)/12)+((1:ℝ)/4)*s)*g6):=by
    have h01:(((557:ℝ)/77)+((-47:ℝ)/77)*s)<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by linarith only [sl,su]
    have h12:(((19:ℝ)/7)+((-1:ℝ)/7)*s)<(((289:ℝ)/77)+((-113:ℝ)/462)*s):=by linarith only [sl,su]
    have K:=gc.slope_mono_adjacent (mem_univ (((557:ℝ)/77)+((-47:ℝ)/77)*s)) (mem_univ (((289:ℝ)/77)+((-113:ℝ)/462)*s)) h01 h12
    change (g4-g6)/((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s))≤(g5-g4)/((((289:ℝ)/77)+((-113:ℝ)/462)*s)-(((19:ℝ)/7)+((-1:ℝ)/7)*s)) at K
    have i1:((((19:ℝ)/7)+((-1:ℝ)/7)*s)-(((557:ℝ)/77)+((-47:ℝ)/77)*s))⁻¹=(((29:ℝ)/12)+((1:ℝ)/4)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    have i2:((((289:ℝ)/77)+((-113:ℝ)/462)*s)-(((19:ℝ)/7)+((-1:ℝ)/7)*s))⁻¹=(((480:ℝ)/11)+((47:ℝ)/11)*s):=by
      apply inv_eq_of_mul_eq_one_left
      ring_nf <;> try rw [hr] <;> ring
    simp only [div_eq_mul_inv] at K i1 i2
    rw [i1,i2] at K
    linarith only [K]
  have C18:0≤((-dc)+z0):=by
    have K:(dc)≤z0:=by rw [hz0]; exact le_max_left _ _
    linarith only [K]
  have C19:0≤(((-1:ℝ)/2)*da+((-1:ℝ)/6)*g0+((-1:ℝ)/3)*g4+z0):=by
    have K:(((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4)≤z0:=by rw [hz0]; exact le_max_right _ _
    linarith only [K]
  have C20:0≤((-dl)+z1):=by
    have K:(dl)≤z1:=by rw [hz1]; exact le_max_left _ _
    linarith only [K]
  have C21:0≤(((-1:ℝ)/2)+(-da)+((-1:ℝ)/2)*g3+z1):=by
    have K:(((1:ℝ)/2)+da+((1:ℝ)/2)*g3)≤z1:=by rw [hz1]; exact le_max_right _ _
    linarith only [K]
  have C22:0≤((-dl)+z2):=by
    have K:(dl)≤z2:=by rw [hz2]; exact le_max_left _ _
    linarith only [K]
  have C24:0≤(z3):=by
    have K:(0:ℝ)≤z3:=by rw [hz3]; exact le_max_left _ _
    linarith only [K]
  have C25:0≤(((-1:ℝ)/2)*da+(((-23:ℝ)/11)+((2:ℝ)/11)*s)*dc+(((6:ℝ)/11)+((-1:ℝ)/11)*s)*dl+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*dq+((-1:ℝ)/3)*g0+((-1:ℝ)/6)*g1+(((4:ℝ)/11)+((-2:ℝ)/33)*s)*z1+(((2:ℝ)/11)+((-1:ℝ)/33)*s)*z2+z3):=by
    have K:(((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2)≤z3:=by rw [hz3]; exact le_max_right _ _
    linarith only [K]
  have C26:0≤((-dc)+z4):=by
    have K:(dc)≤z4:=by rw [hz4]; exact le_max_left _ _
    linarith only [K]
  have C28:0≤(z5):=by
    have K:(0:ℝ)≤z5:=by rw [hz5]; exact le_max_left _ _
    linarith only [K]
  have LB:=fourth_joint_epigraph_convex s hr sl su da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 (by simpa only [one_mul,neg_one_mul] using C3) (by simpa only [one_mul,neg_one_mul] using C7) (by simpa only [one_mul,neg_one_mul] using C8) (by simpa only [one_mul,neg_one_mul] using C9) (by simpa only [one_mul,neg_one_mul] using C11) (by simpa only [one_mul,neg_one_mul] using C12) (by simpa only [one_mul,neg_one_mul] using C13) (by simpa only [one_mul,neg_one_mul] using C14) (by simpa only [one_mul,neg_one_mul] using C15) (by simpa only [one_mul,neg_one_mul] using C18) (by simpa only [one_mul,neg_one_mul] using C19) (by simpa only [one_mul,neg_one_mul] using C20) (by simpa only [one_mul,neg_one_mul] using C21) (by simpa only [one_mul,neg_one_mul] using C22) (by simpa only [one_mul,neg_one_mul] using C24) (by simpa only [one_mul,neg_one_mul] using C25) (by simpa only [one_mul,neg_one_mul] using C26) (by simpa only [one_mul,neg_one_mul] using C28)
  have B:((27:ℝ)-2*s)/321≤((((-1423:ℝ)/3531)+((233:ℝ)/10593)*s)*da+(((-1432:ℝ)/3531)+((38:ℝ)/1177)*s)*dc+(((398:ℝ)/3531)+((-27:ℝ)/1177)*s)*dl+(((-271:ℝ)/4494)+((-65:ℝ)/6741)*s)*dq+(((-3913:ℝ)/28248)+((5:ℝ)/2354)*s)*g0+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g1+((1:ℝ)/12)*g2+(((-2263:ℝ)/14124)+((299:ℝ)/21186)*s)*g4+((1:ℝ)/4)*g5+(((-89:ℝ)/1284)+((-1:ℝ)/963)*s)*g6+(((-89:ℝ)/856)+((-1:ℝ)/642)*s)*g7+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g8+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by convert LB using 1 <;> ring
  have H:=fourth_joint_rare_hidden_jet s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have R:=fourth_joint_rare_revealed_jet s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have T:=rightJet_sub H (rightJet_mul (rightJet_const ((267+4*s)/321)) R)
  have F:RightJet (fun e=>h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e) - (267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)) 0 ((((-1423:ℝ)/3531)+((233:ℝ)/10593)*s)*da+(((-1432:ℝ)/3531)+((38:ℝ)/1177)*s)*dc+(((398:ℝ)/3531)+((-27:ℝ)/1177)*s)*dl+(((-271:ℝ)/4494)+((-65:ℝ)/6741)*s)*dq+(((-3913:ℝ)/28248)+((5:ℝ)/2354)*s)*g0+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g1+((1:ℝ)/12)*g2+(((-2263:ℝ)/14124)+((299:ℝ)/21186)*s)*g4+((1:ℝ)/4)*g5+(((-89:ℝ)/1284)+((-1:ℝ)/963)*s)*g6+(((-89:ℝ)/856)+((-1:ℝ)/642)*s)*g7+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g8+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by
    refine rightJet_rebase T ?_ ?_
    · ring_nf <;> try rw [hr] <;> ring
    · ring_nf <;> try rw [hr] <;> ring
  refine ⟨((((-1423:ℝ)/3531)+((233:ℝ)/10593)*s)*da+(((-1432:ℝ)/3531)+((38:ℝ)/1177)*s)*dc+(((398:ℝ)/3531)+((-27:ℝ)/1177)*s)*dl+(((-271:ℝ)/4494)+((-65:ℝ)/6741)*s)*dq+(((-3913:ℝ)/28248)+((5:ℝ)/2354)*s)*g0+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g1+((1:ℝ)/12)*g2+(((-2263:ℝ)/14124)+((299:ℝ)/21186)*s)*g4+((1:ℝ)/4)*g5+(((-89:ℝ)/1284)+((-1:ℝ)/963)*s)*g6+(((-89:ℝ)/856)+((-1:ℝ)/642)*s)*g7+(((-89:ℝ)/2568)+((-1:ℝ)/1926)*s)*g8+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5),B,?_⟩
  simpa only [sub_zero] using F.2
#print axioms fourth_joint_rare_right_gap
end
end OrderValue
