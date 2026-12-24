import MathProofs.OrderValueRareJointHiddenJet
import MathProofs.OrderValueRareJointRevealedJet
namespace OrderValue
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
theorem fourth_joint_rare_right_gap_sharp_witness :
    let s:=Real.sqrt (102:ℝ)
    let a:=jLo s
    let da:ℝ:= -a/2
    let dl:ℝ:=(1-a)/2
    let dc:ℝ:= -a/4
    let dq:ℝ:=0
    let g:=fun t:ℝ=>max (1-t/(a/2)) 0
    Tendsto (fun e=>(h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)
      -(267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e))/e)
      (𝓝[>] (0:ℝ)) (𝓝 ((27-2*s)/321)):=by
  let s:=Real.sqrt (102:ℝ)
  let a:=jLo s
  let da:ℝ:= -a/2
  let dl:ℝ:=(1-a)/2
  let dc:ℝ:= -a/4
  let dq:ℝ:=0
  let g:=fun t:ℝ=>max (1-t/(a/2)) 0
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have h3:s^3=102*s:=by
    calc
      s^3=s^2*s:=by ring
      _=102*s:=by rw [hr]
  have s0:0≤s:=Real.sqrt_nonneg _
  have sl:(10099504938:ℝ)/10^9≤s:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤(10099504938:ℝ)/10^9-s by linarith)]
  have su:s≤(10099504939:ℝ)/10^9:=by
    by_contra! h
    nlinarith only [hr,s0,h,mul_nonneg s0 (show 0≤s-(10099504939:ℝ)/10^9 by linarith)]
  have ap:0<a:=by dsimp [a,jLo];linarith only [sl,su]
  have cg:Continuous g:=by unfold g;fun_prop
  have gz:g 0=1:=by simp [g]

  let g3:ℝ:=0
  have hg3:g3=g (((24:ℝ)/7)+((-2:ℝ)/7)*s):=by
    have h:a/2≤(((24:ℝ)/7)+((-2:ℝ)/7)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((24:ℝ)/7)+((-2:ℝ)/7)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g3,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g1:ℝ:=0
  have hg1:g1=g (((-5:ℝ)/7)+((1:ℝ)/7)*s):=by
    have h:a/2≤(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((-5:ℝ)/7)+((1:ℝ)/7)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g1,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g0:ℝ:=0
  have hg0:g0=g (1:ℝ):=by
    have h:a/2≤(1:ℝ):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(1:ℝ)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g0,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g2:ℝ:=0
  have hg2:g2=g (((317:ℝ)/77)+((-47:ℝ)/154)*s):=by
    have h:a/2≤(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((317:ℝ)/77)+((-47:ℝ)/154)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g2,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g6:ℝ:=0
  have hg6:g6=g (((557:ℝ)/77)+((-47:ℝ)/77)*s):=by
    have h:a/2≤(((557:ℝ)/77)+((-47:ℝ)/77)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((557:ℝ)/77)+((-47:ℝ)/77)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g6,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g4:ℝ:=0
  have hg4:g4=g (((19:ℝ)/7)+((-1:ℝ)/7)*s):=by
    have h:a/2≤(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((19:ℝ)/7)+((-1:ℝ)/7)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g4,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g5:ℝ:=0
  have hg5:g5=g (((289:ℝ)/77)+((-113:ℝ)/462)*s):=by
    have h:a/2≤(((289:ℝ)/77)+((-113:ℝ)/462)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((289:ℝ)/77)+((-113:ℝ)/462)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g5,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g7:ℝ:=0
  have hg7:g7=g (((31:ℝ)/7)+((-2:ℝ)/7)*s):=by
    have h:a/2≤(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((31:ℝ)/7)+((-2:ℝ)/7)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g7,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let g8:ℝ:=0
  have hg8:g8=g (((821:ℝ)/77)+((-69:ℝ)/77)*s):=by
    have h:a/2≤(((821:ℝ)/77)+((-69:ℝ)/77)*s):=by dsimp [a,jLo];linarith only [sl,su]
    have d:0<a/2:=by positivity
    have Q1:1≤(((821:ℝ)/77)+((-69:ℝ)/77)*s)/(a/2):=(le_div_iff₀ d).mpr (by simpa using h)
    dsimp [g8,g];rw [max_eq_right (sub_nonpos.mpr Q1)]
  let z0:ℝ:=(((-6:ℝ)/7)+((1:ℝ)/14)*s)
  have hz0:z0=max (dc) (((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4):=by
    have U:(dc)=(((-6:ℝ)/7)+((1:ℝ)/14)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4)=(((-6:ℝ)/7)+((1:ℝ)/14)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z0];rw [max_eq_left (show (((-6:ℝ)/7)+((1:ℝ)/14)*s)≤(((-6:ℝ)/7)+((1:ℝ)/14)*s) by linarith only [sl,su])]
  let z1:ℝ:=(((-17:ℝ)/14)+((1:ℝ)/7)*s)
  have hz1:z1=max (dl) (((1:ℝ)/2)+da+((1:ℝ)/2)*g3):=by
    have U:(dl)=(((-17:ℝ)/14)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(((1:ℝ)/2)+da+((1:ℝ)/2)*g3)=(((-17:ℝ)/14)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z1];rw [max_eq_left (show (((-17:ℝ)/14)+((1:ℝ)/7)*s)≤(((-17:ℝ)/14)+((1:ℝ)/7)*s) by linarith only [sl,su])]
  let z2:ℝ:=(((-17:ℝ)/14)+((1:ℝ)/7)*s)
  have hz2:z2=max (dl) (da):=by
    have U:(dl)=(((-17:ℝ)/14)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(da)=(((-12:ℝ)/7)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z2];rw [max_eq_left (show (((-12:ℝ)/7)+((1:ℝ)/7)*s)≤(((-17:ℝ)/14)+((1:ℝ)/7)*s) by linarith only [sl,su])]
  let z3:ℝ:=(0:ℝ)
  have hz3:z3=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2):=by
    have U:(0:ℝ)=(0:ℝ):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2)=(0:ℝ):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z3];rw [max_eq_left (show (0:ℝ)≤(0:ℝ) by linarith only [sl,su])]
  let z4:ℝ:=(((-6:ℝ)/7)+((1:ℝ)/14)*s)
  have hz4:z4=max (dc) (((1:ℝ)/2)*da):=by
    have U:(dc)=(((-6:ℝ)/7)+((1:ℝ)/14)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(((1:ℝ)/2)*da)=(((-6:ℝ)/7)+((1:ℝ)/14)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z4];rw [max_eq_left (show (((-6:ℝ)/7)+((1:ℝ)/14)*s)≤(((-6:ℝ)/7)+((1:ℝ)/14)*s) by linarith only [sl,su])]
  let z5:ℝ:=(0:ℝ)
  have hz5:z5=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    have U:(0:ℝ)=(0:ℝ):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2)=(0:ℝ):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z5];rw [max_eq_left (show (0:ℝ)≤(0:ℝ) by linarith only [sl,su])]
  let z6:ℝ:=(((-5:ℝ)/7)+((1:ℝ)/7)*s)
  have hz6:z6=max (dl) ((1:ℝ)+da):=by
    have U:(dl)=(((-17:ℝ)/14)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4,z5] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:((1:ℝ)+da)=(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4,z5] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z6];rw [max_eq_right (show (((-17:ℝ)/14)+((1:ℝ)/7)*s)≤(((-5:ℝ)/7)+((1:ℝ)/7)*s) by linarith only [sl,su])]
  let z7:ℝ:=(((-17:ℝ)/14)+((1:ℝ)/7)*s)
  have hz7:z7=max (dl) (da+g3):=by
    have U:(dl)=(((-17:ℝ)/14)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4,z5,z6] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    have V:(da+g3)=(((-12:ℝ)/7)+((1:ℝ)/7)*s):=by dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4,z5,z6] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
    rw [U,V];dsimp [z7];rw [max_eq_left (show (((-12:ℝ)/7)+((1:ℝ)/7)*s)≤(((-17:ℝ)/14)+((1:ℝ)/7)*s) by linarith only [sl,su])]
  have H:=fourth_joint_rare_hidden_jet s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have R:=fourth_joint_rare_revealed_jet s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have T:=rightJet_sub H (rightJet_mul (rightJet_const ((267+4*s)/321)) R)
  have F:RightJet (fun e=>h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e) - (267+4*s)/321*r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)) 0 ((27-2*s)/321):=by
    refine rightJet_rebase T ?_ ?_
    · ring_nf <;> try rw [hr] <;> ring
    · dsimp [da,dl,dc,dq,a,jLo,g3,g1,g0,g2,g6,g4,g5,g7,g8,z0,z1,z2,z3,z4,z5,z6,z7] <;> ring_nf <;> (first | (simp only [hr,h3] <;> ring_nf) | ring_nf)
  simpa only [sub_zero] using F.2
#print axioms fourth_joint_rare_right_gap_sharp_witness
end
end OrderValue
