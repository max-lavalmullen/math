import MathProofs.OrderValueRareJointHiddenJet
import MathProofs.OrderValueRareJointRevealedJet
import MathProofs.OrderValueJointEpigraph
import Mathlib.Analysis.Convex.Slope
namespace OrderValue
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false

theorem fourth_joint_rare_ratio_limit
    (g:ℝ→ℝ)(cg:Continuous g)(gz:g 0=1)
    (ga:Antitone g)(gp:∀ t,0≤t→0≤g t)
    (gc:ConvexOn ℝ (univ:Set ℝ) g)
    (da dl dc dq:ℝ):
    let s:=Real.sqrt (102:ℝ)
    Tendsto (fun e=>r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)) (𝓝[>] (0:ℝ)) (𝓝 (391/77-57/154*s)):=by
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
  have R:=fourth_joint_rare_revealed_jet s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  convert R.1 using 1 <;> dsimp [s] <;> ring
#print axioms fourth_joint_rare_ratio_limit
end
end OrderValue
