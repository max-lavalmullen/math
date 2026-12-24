import MathProofs.OrderValueJointRareStage
import MathProofs.OrderValueFourOfferCompression
namespace OrderValue
noncomputable section
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
theorem fourth_joint_rare_hidden_jet (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (g:ℝ→ℝ)(cg:Continuous g)(gz:g 0=1)
    (da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7:ℝ)
    (hg3:g3=g (((24:ℝ)/7)+((-2:ℝ)/7)*s))
    (hg1:g1=g (((-5:ℝ)/7)+((1:ℝ)/7)*s))
    (hg0:g0=g (1:ℝ))
    (hg2:g2=g (((317:ℝ)/77)+((-47:ℝ)/154)*s))
    (hg6:g6=g (((557:ℝ)/77)+((-47:ℝ)/77)*s))
    (hg4:g4=g (((19:ℝ)/7)+((-1:ℝ)/7)*s))
    (hg5:g5=g (((289:ℝ)/77)+((-113:ℝ)/462)*s))
    (hg7:g7=g (((31:ℝ)/7)+((-2:ℝ)/7)*s))
    (hg8:g8=g (((821:ℝ)/77)+((-69:ℝ)/77)*s))
    (hz0:z0=max (dc) (((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4))
    (hz1:z1=max (dl) (((1:ℝ)/2)+da+((1:ℝ)/2)*g3))
    (hz2:z2=max (dl) (da))
    (hz3:z3=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2))
    (hz4:z4=max (dc) (((1:ℝ)/2)*da))
    (hz5:z5=max (0:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2))
    (hz6:z6=max (dl) ((1:ℝ)+da))
    (hz7:z7=max (dl) (da+g3)):
    RightJet (fun e=>h4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g0+((1:ℝ)/12)*g2+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g4+((1:ℝ)/4)*g5+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by
  have j000:RightJet (fun e=>jointStageD g e (0)) (0:ℝ) ((1:ℝ)):=by
    have T:=rightJet_jointD (rightJet_const 0) cg
    rw [gz] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j001:RightJet (fun e=>jointStageC e (jointStageD g e (0))) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageD g e (0))) (1:ℝ) (0:ℝ):=by
      have hx:(0:ℝ)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j002:RightJet (fun e=>jointStageC e (0)) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (0)) (1:ℝ) (0:ℝ):=by
      have hx:(0:ℝ)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j003:RightJet (fun e=>jointStageD g e (jointStageC e (0))) (1:ℝ) (g0):=by
    have T:=rightJet_jointD j002 cg
    rw [←hg0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j004:RightJet (fun e=>((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2) (1:ℝ) (((1:ℝ)/2)*g0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j001 j003) 2) ?_ ?_
    · ring
    · ring
  have j005:RightJet (fun e=>jointStageB s dl dc dq e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2)) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*g0):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2)) (1:ℝ) (((1:ℝ)/2)*g0):=by
      have hx:jLo s<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j004 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(1:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j004 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j006:RightJet (fun e=>jointStageB s dl dc dq e (0)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (0)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (dl):=by
      have hx:(0:ℝ)<jLo s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jLo s) dl) (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (0)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(0:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j007:RightJet (fun e=>jointStageD g e (jointStageB s dl dc dq e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+g1):=by
    have T:=rightJet_jointD j006 cg
    rw [←hg1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j008:RightJet (fun e=>jointStageB s dl dc dq e (jointStageD g e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageD g e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (dl):=by
      have hx:(0:ℝ)<jLo s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jLo s) dl) j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageD g e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(0:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j009:RightJet (fun e=>((jointStageD g e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageD g e (0))))/2) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j007 j008) 2) ?_ ?_
    · ring
    · ring
  have j010:RightJet (fun e=>jointStageC e (((jointStageD g e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageD g e (0))))/2)) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (((jointStageD g e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageD g e (0))))/2)) (1:ℝ) (0:ℝ):=by
      have hx:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j009 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j011:RightJet (fun e=>jointStageB s dl dc dq e (jointStageC e (0))) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageC e (0))) (1:ℝ) (0:ℝ):=by
      have hx:jLo s<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j002 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageC e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(1:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j002 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j012:RightJet (fun e=>jointStageC e (jointStageB s dl dc dq e (0))) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageB s dl dc dq e (0))) (1:ℝ) (0:ℝ):=by
      have hx:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j006 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j013:RightJet (fun e=>((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j011 j012) 2) ?_ ?_
    · ring
    · ring
  have j014:RightJet (fun e=>jointStageD g e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2)) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+g2):=by
    have T:=rightJet_jointD j013 cg
    rw [←hg2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j015:RightJet (fun e=>((jointStageB s dl dc dq e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2)))/3) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+((1:ℝ)/3)*g2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j005 j010) j014) 3) ?_ ?_
    · ring
    · ring
  have j016:RightJet (fun e=>jointStageARare s da e (((jointStageB s dl dc dq e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2)))/3)) (((83:ℝ)/11)+((-13:ℝ)/22)*s) (da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+((1:ℝ)/3)*g2):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j015) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j017:RightJet (fun e=>((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2) (1:ℝ) (((1:ℝ)/2)*g0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j001 j003) 2) ?_ ?_
    · ring
    · ring
  have j018:RightJet (fun e=>jointStageARare s da e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2)) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+((1:ℝ)/2)*g0):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j017) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j019:RightJet (fun e=>jointStageARare s da e (0)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) (rightJet_const 0)) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j020:RightJet (fun e=>jointStageD g e (jointStageARare s da e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (da+g3):=by
    have T:=rightJet_jointD j019 cg
    rw [←hg3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j021:RightJet (fun e=>jointStageARare s da e (jointStageD g e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) ((1:ℝ)+da):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j000) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j022:RightJet (fun e=>((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (((1:ℝ)/2)+da+((1:ℝ)/2)*g3):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j020 j021) 2) ?_ ?_
    · ring
    · ring
  have j023:RightJet (fun e=>jointStageC e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2)) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2)) (1:ℝ) (0:ℝ):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j022 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j024:RightJet (fun e=>jointStageARare s da e (jointStageC e (0))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j002) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j025:RightJet (fun e=>jointStageC e (jointStageARare s da e (0))) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageARare s da e (0))) (1:ℝ) (0:ℝ):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j019 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j026:RightJet (fun e=>((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j024 j025) 2) ?_ ?_
    · ring
    · ring
  have j027:RightJet (fun e=>jointStageD g e (((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+g4):=by
    have T:=rightJet_jointD j026 cg
    rw [←hg4] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j028:RightJet (fun e=>((jointStageARare s da e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2)))/3) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j018 j023) j027) 3) ?_ ?_
    · ring
    · ring
  have j029:RightJet (fun e=>jointStageB s dl dc dq e (((jointStageARare s da e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) ((((-6:ℝ)/11)+((1:ℝ)/11)*s)*da+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*g4+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*z0):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (((jointStageARare s da e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4):=by
      have hx:jLo s<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j028 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (((jointStageARare s da e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (z0):=by
      have T:=rightJet_max_same (rightJet_affine (jHi s) dc) j028
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz0] <;> rfl
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j030:RightJet (fun e=>((jointStageB s dl dc dq e (jointStageD g e (0)))+(jointStageD g e (jointStageB s dl dc dq e (0))))/2) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j008 j007) 2) ?_ ?_
    · ring
    · ring
  have j031:RightJet (fun e=>jointStageARare s da e (((jointStageB s dl dc dq e (jointStageD g e (0)))+(jointStageD g e (jointStageB s dl dc dq e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j030) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j032:RightJet (fun e=>((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (((1:ℝ)/2)+da+((1:ℝ)/2)*g3):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j020 j021) 2) ?_ ?_
    · ring
    · ring
  have j033:RightJet (fun e=>jointStageB s dl dc dq e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z1):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (z1):=by
      have T:=rightJet_max_same (rightJet_affine (jLo s) dl) j032
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz1] <;> rfl
    have U:RightJet (fun e=>max (jHi s+e*dc) (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j032 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j034:RightJet (fun e=>jointStageARare s da e (jointStageB s dl dc dq e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j006) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j035:RightJet (fun e=>jointStageB s dl dc dq e (jointStageARare s da e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z2):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageARare s da e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (z2):=by
      have T:=rightJet_max_same (rightJet_affine (jLo s) dl) j019
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz2] <;> rfl
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageARare s da e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j019 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j036:RightJet (fun e=>((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j034 j035) 2) ?_ ?_
    · ring
    · ring
  have j037:RightJet (fun e=>jointStageD g e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+g0+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    have T:=rightJet_jointD j036 cg
    rw [←hg0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j038:RightJet (fun e=>((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageD g e (0)))+(jointStageD g e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j031 j033) j037) 3) ?_ ?_
    · ring
    · ring
  have j039:RightJet (fun e=>jointStageC e (((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageD g e (0)))+(jointStageD g e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3)) (1:ℝ) (z3):=by
    have L:RightJet (fun e=>max (1:ℝ) (((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageD g e (0)))+(jointStageD g e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3)) (1:ℝ) (z3):=by
      have T:=rightJet_max_same (rightJet_const 1) j038
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz3] <;> rfl
    exact L
  have j040:RightJet (fun e=>((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j011 j012) 2) ?_ ?_
    · ring
    · ring
  have j041:RightJet (fun e=>jointStageARare s da e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2)) (((83:ℝ)/11)+((-13:ℝ)/22)*s) (da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j040) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j042:RightJet (fun e=>((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j025 j024) 2) ?_ ?_
    · ring
    · ring
  have j043:RightJet (fun e=>jointStageB s dl dc dq e (((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) ((((-6:ℝ)/11)+((1:ℝ)/11)*s)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*z4):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da):=by
      have hx:jLo s<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j042 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (z4):=by
      have T:=rightJet_max_same (rightJet_affine (jHi s) dc) j042
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz4] <;> rfl
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j044:RightJet (fun e=>((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j034 j035) 2) ?_ ?_
    · ring
    · ring
  have j045:RightJet (fun e=>jointStageC e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)) (1:ℝ) (z5):=by
    have L:RightJet (fun e=>max (1:ℝ) (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)) (1:ℝ) (z5):=by
      have T:=rightJet_max_same (rightJet_const 1) j044
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz5] <;> rfl
    exact L
  have j046:RightJet (fun e=>((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2))+(jointStageC e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+(((23:ℝ)/33)+((-2:ℝ)/33)*s)*z4+((1:ℝ)/3)*z5):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j041 j043) j045) 3) ?_ ?_
    · ring
    · ring
  have j047:RightJet (fun e=>jointStageD g e (((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2))+(jointStageC e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3)) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+g5+(((23:ℝ)/33)+((-2:ℝ)/33)*s)*z4+((1:ℝ)/3)*z5):=by
    have T:=rightJet_jointD j046 cg
    rw [←hg5] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j048:RightJet (fun e=>((jointStageARare s da e (((jointStageB s dl dc dq e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2)))/3))+(jointStageB s dl dc dq e (((jointStageARare s da e (((jointStageC e (jointStageD g e (0)))+(jointStageD g e (jointStageC e (0))))/2))+(jointStageC e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageC e (0)))+(jointStageC e (jointStageARare s da e (0))))/2)))/3))+(jointStageC e (((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageD g e (0)))+(jointStageD g e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageD g e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageD g e (0))))/2))+(jointStageD g e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3))+(jointStageD g e (((jointStageARare s da e (((jointStageB s dl dc dq e (jointStageC e (0)))+(jointStageC e (jointStageB s dl dc dq e (0))))/2))+(jointStageB s dl dc dq e (((jointStageC e (jointStageARare s da e (0)))+(jointStageARare s da e (jointStageC e (0))))/2))+(jointStageC e (((jointStageARare s da e (jointStageB s dl dc dq e (0)))+(jointStageB s dl dc dq e (jointStageARare s da e (0))))/2)))/3)))/4) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g0+((1:ℝ)/12)*g2+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g4+((1:ℝ)/4)*g5+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add (rightJet_add j016 j029) j039) j047) 4) ?_ ?_
    · ring
    · ring
  simpa only [h4F,hF,avgF,pairF] using j048
#print axioms fourth_joint_rare_hidden_jet
end
end OrderValue
