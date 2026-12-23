import MathProofs.OrderValueJointRareStage
namespace OrderValue
noncomputable section
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
theorem fourth_joint_rare_revealed_block3 (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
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
    RightJet (fun e=>((jointStageD g e (jointStageARare s da e (jointStageB s dl dc dq e (jointStageC e (0)))))+(jointStageD g e (jointStageARare s da e (jointStageC e (jointStageB s dl dc dq e (0)))))+(jointStageD g e (jointStageB s dl dc dq e (jointStageARare s da e (jointStageC e (0)))))+(jointStageD g e (jointStageB s dl dc dq e (jointStageC e (jointStageARare s da e (0)))))+(jointStageD g e (jointStageC e (jointStageARare s da e (jointStageB s dl dc dq e (0)))))+(jointStageD g e (jointStageC e (jointStageB s dl dc dq e (jointStageARare s da e (0))))))) (((2346:ℝ)/77)+((-171:ℝ)/77)*s) ((4:ℝ)*da+(((69:ℝ)/11)+((-6:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((19:ℝ)/7)+((-1:ℝ)/7)*s)*dq+g0+g4+g6+(2:ℝ)*g7+g8):=by
  have j000:RightJet (fun e=>jointStageC e (0)) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (0)) (1:ℝ) (0:ℝ):=by
      have hx:(0:ℝ)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j001:RightJet (fun e=>jointStageB s dl dc dq e (jointStageC e (0))) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageC e (0))) (1:ℝ) (0:ℝ):=by
      have hx:jLo s<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageC e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(1:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j002:RightJet (fun e=>jointStageARare s da e (jointStageB s dl dc dq e (jointStageC e (0)))) (((821:ℝ)/77)+((-69:ℝ)/77)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j001) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j003:RightJet (fun e=>jointStageD g e (jointStageARare s da e (jointStageB s dl dc dq e (jointStageC e (0))))) (((821:ℝ)/77)+((-69:ℝ)/77)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+g8):=by
    have T:=rightJet_jointD j002 cg
    rw [←hg8] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j004:RightJet (fun e=>jointStageB s dl dc dq e (0)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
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
  have j005:RightJet (fun e=>jointStageC e (jointStageB s dl dc dq e (0))) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageB s dl dc dq e (0))) (1:ℝ) (0:ℝ):=by
      have hx:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j004 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j006:RightJet (fun e=>jointStageARare s da e (jointStageC e (jointStageB s dl dc dq e (0)))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j005) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j007:RightJet (fun e=>jointStageD g e (jointStageARare s da e (jointStageC e (jointStageB s dl dc dq e (0))))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+g7):=by
    have T:=rightJet_jointD j006 cg
    rw [←hg7] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j008:RightJet (fun e=>jointStageARare s da e (jointStageC e (0))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j000) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j009:RightJet (fun e=>jointStageB s dl dc dq e (jointStageARare s da e (jointStageC e (0)))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageARare s da e (jointStageC e (0)))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
      have hx:jLo s<(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j008 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageARare s da e (jointStageC e (0)))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
      have hx:jHi s<(((31:ℝ)/7)+((-2:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jHi s) dc) j008 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j010:RightJet (fun e=>jointStageD g e (jointStageB s dl dc dq e (jointStageARare s da e (jointStageC e (0))))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+g7):=by
    have T:=rightJet_jointD j009 cg
    rw [←hg7] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j011:RightJet (fun e=>jointStageARare s da e (0)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (da):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) (rightJet_const 0)) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j012:RightJet (fun e=>jointStageC e (jointStageARare s da e (0))) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageARare s da e (0))) (1:ℝ) (0:ℝ):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j011 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j013:RightJet (fun e=>jointStageB s dl dc dq e (jointStageC e (jointStageARare s da e (0)))) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageC e (jointStageARare s da e (0)))) (1:ℝ) (0:ℝ):=by
      have hx:jLo s<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_affine (jLo s) dl) j012 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageC e (jointStageARare s da e (0)))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(1:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j012 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j014:RightJet (fun e=>jointStageD g e (jointStageB s dl dc dq e (jointStageC e (jointStageARare s da e (0))))) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+g6):=by
    have T:=rightJet_jointD j013 cg
    rw [←hg6] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j015:RightJet (fun e=>jointStageARare s da e (jointStageB s dl dc dq e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
    refine rightJet_rebase (rightJet_jointARare s da (by dsimp [jLo]; linarith only [sl,su]) j004) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j016:RightJet (fun e=>jointStageC e (jointStageARare s da e (jointStageB s dl dc dq e (0)))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageARare s da e (jointStageB s dl dc dq e (0)))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
      have hx:(1:ℝ)<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_right (rightJet_const 1) j015 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j017:RightJet (fun e=>jointStageD g e (jointStageC e (jointStageARare s da e (jointStageB s dl dc dq e (0))))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+g4):=by
    have T:=rightJet_jointD j016 cg
    rw [←hg4] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j018:RightJet (fun e=>jointStageB s dl dc dq e (jointStageARare s da e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z2):=by
    have L:RightJet (fun e=>max (jLo s+e*dl) (jointStageARare s da e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (z2):=by
      have T:=rightJet_max_same (rightJet_affine (jLo s) dl) j011
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rw [hz2] <;> rfl
    have U:RightJet (fun e=>max (jHi s+e*dc) (jointStageARare s da e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_affine (jHi s) dc) j011 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    refine rightJet_rebase (rightJet_jointB s dl dc dq L U) ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j019:RightJet (fun e=>jointStageC e (jointStageB s dl dc dq e (jointStageARare s da e (0)))) (1:ℝ) (0:ℝ):=by
    have L:RightJet (fun e=>max (1:ℝ) (jointStageB s dl dc dq e (jointStageARare s da e (0)))) (1:ℝ) (0:ℝ):=by
      have hx:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_max_left (rightJet_const 1) j018 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    exact L
  have j020:RightJet (fun e=>jointStageD g e (jointStageC e (jointStageB s dl dc dq e (jointStageARare s da e (0))))) (1:ℝ) (g0):=by
    have T:=rightJet_jointD j019 cg
    rw [←hg0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  refine rightJet_rebase (rightJet_add (rightJet_add (rightJet_add (rightJet_add (rightJet_add j003 j007) j010) j014) j017) j020) ?_ ?_
  · ring
  · ring
#print axioms fourth_joint_rare_revealed_block3
end
end OrderValue
