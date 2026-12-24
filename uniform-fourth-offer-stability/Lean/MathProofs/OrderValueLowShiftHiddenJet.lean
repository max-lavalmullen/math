import MathProofs.OrderValueLowShiftStage
import MathProofs.OrderValueFourOfferCompression
namespace OrderValue
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
theorem fourth_low_shift_hidden_jet (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
    (g U0 U1 U2 pL pC pH p p0:ℝ→ℝ)(cg:Continuous g)(gz:g 0=1)
    (cpL:Continuous pL)(cpC:Continuous pC)(cpH:Continuous pH)(cp0:Continuous p0)(tr0:Tendsto (fun t=>p0 t-t) atTop (𝓝 0))
    (cU0:Continuous U0)(cU1:Continuous U1)(cU2:Continuous U2)
    (da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7:ℝ)
    (hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)(ha0:a0shift=p0 0)(ha1:a1shift=p0 1)
    (tlL:Tendsto pL atBot (𝓝 dl))(trL:Tendsto (fun t=>pL t-t) atTop (𝓝 0))
    (tlC:Tendsto pC atBot (𝓝 dc))(trC:Tendsto (fun t=>pC t-t) atTop (𝓝 0))
    (tlH:Tendsto pH atBot (𝓝 dh))(trH:Tendsto (fun t=>pH t-t) atTop (𝓝 0))
    (hu0_0:u0_0=U0 (0:ℝ))
    (hu0_1:u0_1=U0 (((-5:ℝ)/7)+((1:ℝ)/7)*s))
    (hu0_2:u0_2=U0 (1:ℝ))
    (hu0_3:u0_3=U0 (((317:ℝ)/77)+((-47:ℝ)/154)*s))
    (hu0_4:u0_4=U0 (((557:ℝ)/77)+((-47:ℝ)/77)*s))
    (hu1_0:u1_0=U1 (0:ℝ))
    (hu1_1:u1_1=U1 (((24:ℝ)/7)+((-2:ℝ)/7)*s))
    (hu1_2:u1_2=U1 (1:ℝ))
    (hu1_3:u1_3=U1 (((19:ℝ)/7)+((-1:ℝ)/7)*s))
    (hu1_4:u1_4=U1 (((31:ℝ)/7)+((-2:ℝ)/7)*s))
    (hu2_0:u2_0=U2 (0:ℝ))
    (hu2_1:u2_1=U2 (((24:ℝ)/7)+((-2:ℝ)/7)*s))
    (hu2_2:u2_2=U2 (((-5:ℝ)/7)+((1:ℝ)/7)*s))
    (hu2_3:u2_3=U2 (1:ℝ))
    (hu2_4:u2_4=U2 (((19:ℝ)/7)+((-1:ℝ)/7)*s))
    (hg3:g3=g (((24:ℝ)/7)+((-2:ℝ)/7)*s))
    (hg1:g1=g (((-5:ℝ)/7)+((1:ℝ)/7)*s))
    (hg0:g0=g (1:ℝ))
    (hg2:g2=g (((317:ℝ)/77)+((-47:ℝ)/154)*s))
    (hg6:g6=g (((557:ℝ)/77)+((-47:ℝ)/77)*s))
    (hg4:g4=g (((19:ℝ)/7)+((-1:ℝ)/7)*s))
    (hg5:g5=g (((289:ℝ)/77)+((-113:ℝ)/462)*s))
    (hg7:g7=g (((31:ℝ)/7)+((-2:ℝ)/7)*s))
    (hg8:g8=g (((821:ℝ)/77)+((-69:ℝ)/77)*s))
    (hz0:z0=pC (((1:ℝ)/2)*da+dh+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1))
    (hz1:z1=pL (((1:ℝ)/2)*a0shift+((1:ℝ)/2)*a1shift+da+((1:ℝ)/2)*g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0))
    (hz2:z2=pL (a0shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0))
    (hz3:z3=pH (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2))
    (hz4:z4=pC (((1:ℝ)/2)*da+dh+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1))
    (hz5:z5=pH (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2))
    (hz6:z6=pL (a1shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0))
    (hz7:z7=pL (a0shift+da+g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0)):
    RightJet (fun e=>h4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((-25:ℝ)/66)+((1:ℝ)/11)*s)*dh+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g0+((1:ℝ)/12)*g2+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g4+((1:ℝ)/4)*g5+(((-25:ℝ)/21)+((1:ℝ)/14)*s)*kap+(((4:ℝ)/11)+((-2:ℝ)/33)*s)*lam0+(((-80:ℝ)/77)+((47:ℝ)/462)*s)*lam1+(((-96:ℝ)/77)+((41:ℝ)/462)*s)*lam2+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u0_2+((1:ℝ)/3)*u0_3+((1:ℝ)/6)*u1_2+((1:ℝ)/3)*u1_3+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*u2_0+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u2_1+((1:ℝ)/6)*u2_2+((1:ℝ)/3)*u2_3+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by
  have j000:RightJet (fun e=>jointStageD g e (0)) (0:ℝ) ((1:ℝ)):=by
    have T:=rightJet_jointD (rightJet_const 0) cg
    rw [gz] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j001:RightJet (fun e=>spreadMixC pH U2 lam2 e (jointStageD g e (0))) (1:ℝ) (dh+(-lam2)+u2_0):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (jointStageD g e (0))) (1:ℝ) (dh):=by
      have hx:(0:ℝ)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlH j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStage 1 pH e (jointStageD g e (0))) (1:ℝ) (dh):=by
      exact L
    have T:=rightJet_mixStage j000 Base cU2 lam2
    rw [←hu2_0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j002:RightJet (fun e=>spreadMixC pH U2 lam2 e (0)) (1:ℝ) (dh+(-lam2)+u2_0):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (0)) (1:ℝ) (dh):=by
      have hx:(0:ℝ)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlH (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStage 1 pH e (0)) (1:ℝ) (dh):=by
      exact L
    have T:=rightJet_mixStage (rightJet_const 0) Base cU2 lam2
    rw [←hu2_0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j003:RightJet (fun e=>jointStageD g e (spreadMixC pH U2 lam2 e (0))) (1:ℝ) (dh+g0+(-lam2)+u2_0):=by
    have T:=rightJet_jointD j002 cg
    rw [←hg0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j004:RightJet (fun e=>((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2) (1:ℝ) (dh+((1:ℝ)/2)*g0+(-lam2)+u2_0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j001 j003) 2) ?_ ?_
    · ring
    · ring
  have j005:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*g0+(((-480:ℝ)/77)+((47:ℝ)/77)*s)*lam1+(((12:ℝ)/11)+((-2:ℝ)/11)*s)*lam2+u1_2+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*u2_0):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (1:ℝ) (dh+((1:ℝ)/2)*g0+(-lam2)+u2_0):=by
      have hx:jLo s<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_right trL j004 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(1:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlC j004 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*g0+(((12:ℝ)/11)+((-2:ℝ)/11)*s)*lam2+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*u2_0):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j004 Base cU1 lam1
    rw [←hu1_2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j006:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (0)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (0)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (dl):=by
      have hx:(0:ℝ)<jLo s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlL (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (0)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(0:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlC (rightJet_const 0) hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (0)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage (rightJet_const 0) Base cU1 lam1
    rw [←hu1_0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j007:RightJet (fun e=>jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+g1+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
    have T:=rightJet_jointD j006 cg
    rw [←hg1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j008:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (jointStageD g e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (dl):=by
      have hx:(0:ℝ)<jLo s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlL j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (jointStageD g e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(0:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlC j000 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (jointStageD g e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j000 Base cU1 lam1
    rw [←hu1_0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j009:RightJet (fun e=>((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j007 j008) 2) ?_ ?_
    · ring
    · ring
  have j010:RightJet (fun e=>spreadMixC pH U2 lam2 e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2)) (1:ℝ) (dh+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam2+u2_2):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2)) (1:ℝ) (dh):=by
      have hx:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlH j009 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStage 1 pH e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2)) (1:ℝ) (dh):=by
      exact L
    have T:=rightJet_mixStage j009 Base cU2 lam2
    rw [←hu2_2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j011:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0))) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+(((-480:ℝ)/77)+((47:ℝ)/77)*s)*lam1+(((12:ℝ)/11)+((-2:ℝ)/11)*s)*lam2+u1_2+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*u2_0):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (spreadMixC pH U2 lam2 e (0))) (1:ℝ) (dh+(-lam2)+u2_0):=by
      have hx:jLo s<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_right trL j002 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (spreadMixC pH U2 lam2 e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(1:ℝ)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlC j002 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (spreadMixC pH U2 lam2 e (0))) (((557:ℝ)/77)+((-47:ℝ)/77)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((12:ℝ)/7)+((-1:ℝ)/7)*s)*dq+(((12:ℝ)/11)+((-2:ℝ)/11)*s)*lam2+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*u2_0):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j002 Base cU1 lam1
    rw [←hu1_2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j012:RightJet (fun e=>spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))) (1:ℝ) (dh+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam2+u2_2):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (spreadMixB s dq pL pC U1 lam1 e (0))) (1:ℝ) (dh):=by
      have hx:(((-5:ℝ)/7)+((1:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlH j006 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStage 1 pH e (spreadMixB s dq pL pC U1 lam1 e (0))) (1:ℝ) (dh):=by
      exact L
    have T:=rightJet_mixStage j006 Base cU2 lam2
    rw [←hu2_2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j013:RightJet (fun e=>((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j011 j012) 2) ?_ ?_
    · ring
    · ring
  have j014:RightJet (fun e=>jointStageD g e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+g2+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
    have T:=rightJet_jointD j013 cg
    rw [←hg2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j015:RightJet (fun e=>((spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2))+(jointStageD g e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)))/3) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+((1:ℝ)/3)*g2+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j005 j010) j014) 3) ?_ ?_
    · ring
    · ring
  have j016:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2))+(jointStageD g e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)))/3)) (((83:ℝ)/11)+((-13:ℝ)/22)*s) (da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+((1:ℝ)/3)*g2+(((-317:ℝ)/77)+((47:ℝ)/154)*s)*kap+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+u0_3+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (((spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2))+(jointStageD g e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)))/3)) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+((1:ℝ)/3)*g2+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
      have vp:0<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
      exact rightJet_tail_spread_right tr0 j015 vp
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (((spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2))+(jointStageD g e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)))/3)) (((83:ℝ)/11)+((-13:ℝ)/22)*s) (da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+((1:ℝ)/3)*g2+(((-317:ℝ)/77)+((47:ℝ)/154)*s)*kap+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j015 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j015 Base cU0 lam0
    rw [←hu0_3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j017:RightJet (fun e=>((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2) (1:ℝ) (dh+((1:ℝ)/2)*g0+(-lam2)+u2_0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j001 j003) 2) ?_ ?_
    · ring
    · ring
  have j018:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+dh+((1:ℝ)/2)*g0+(-kap)+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+(-lam2)+u0_2+u2_0):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (1:ℝ) (dh+((1:ℝ)/2)*g0+(-lam2)+u2_0):=by
      have vp:0<(1:ℝ):=by linarith only [sl,su]
      exact rightJet_tail_spread_right tr0 j017 vp
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2)) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+dh+((1:ℝ)/2)*g0+(-kap)+(-lam2)+u2_0):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j017 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j017 Base cU0 lam0
    rw [←hu0_2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j019:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (0)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (a0shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (0)) (0:ℝ) (a0shift):=by
      have T:=rightJet_spread_tie cp0 (rightJet_const 0)
      rw [←ha0] at T
      exact T
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (0)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (a0shift+da):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp (rightJet_const 0) N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage (rightJet_const 0) Base cU0 lam0
    rw [←hu0_0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j020:RightJet (fun e=>jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (a0shift+da+g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=by
    have T:=rightJet_jointD j019 cg
    rw [←hg3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j021:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (a1shift+da+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (jointStageD g e (0))) (0:ℝ) (a1shift):=by
      have T:=rightJet_spread_tie cp0 j000
      rw [←ha1] at T
      exact T
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (jointStageD g e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (a1shift+da):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j000 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j000 Base cU0 lam0
    rw [←hu0_0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j022:RightJet (fun e=>((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (((1:ℝ)/2)*a0shift+((1:ℝ)/2)*a1shift+da+((1:ℝ)/2)*g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j020 j021) 2) ?_ ?_
    · ring
    · ring
  have j023:RightJet (fun e=>spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (1:ℝ) (dh+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam2+u2_1):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (1:ℝ) (dh):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlH j022 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStage 1 pH e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (1:ℝ) (dh):=by
      exact L
    have T:=rightJet_mixStage j022 Base cU2 lam2
    rw [←hu2_1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j024:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+dh+(-kap)+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+(-lam2)+u0_2+u2_0):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (spreadMixC pH U2 lam2 e (0))) (1:ℝ) (dh+(-lam2)+u2_0):=by
      have vp:0<(1:ℝ):=by linarith only [sl,su]
      exact rightJet_tail_spread_right tr0 j002 vp
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (spreadMixC pH U2 lam2 e (0))) (((31:ℝ)/7)+((-2:ℝ)/7)*s) (da+dh+(-kap)+(-lam2)+u2_0):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j002 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j002 Base cU0 lam0
    rw [←hu0_2] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j025:RightJet (fun e=>spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))) (1:ℝ) (dh+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam2+u2_1):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (lowShiftMixA s da p p0 U0 lam0 e (0))) (1:ℝ) (dh):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<(1:ℝ):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlH j019 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStage 1 pH e (lowShiftMixA s da p p0 U0 lam0 e (0))) (1:ℝ) (dh):=by
      exact L
    have T:=rightJet_mixStage j019 Base cU2 lam2
    rw [←hu2_1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j026:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+dh+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j024 j025) 2) ?_ ?_
    · ring
    · ring
  have j027:RightJet (fun e=>jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+dh+g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=by
    have T:=rightJet_jointD j026 cg
    rw [←hg4] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j028:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+dh+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j018 j023) j027) 3) ?_ ?_
    · ring
    · ring
  have j029:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) ((((-6:ℝ)/11)+((1:ℝ)/11)*s)*da+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*g4+(((6:ℝ)/11)+((-1:ℝ)/11)*s)*kap+(((348:ℝ)/77)+((-36:ℝ)/77)*s)*lam0+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u0_2+u1_3+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_1+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*z0):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+dh+((1:ℝ)/6)*g0+((1:ℝ)/3)*g4+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=by
      have hx:jLo s<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_right trL j028 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (z0):=by
      have T:=rightJet_spread_tie cpC j028
      rw [←hz0] at T
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rfl
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) ((((-6:ℝ)/11)+((1:ℝ)/11)*s)*da+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*g0+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*g4+(((6:ℝ)/11)+((-1:ℝ)/11)*s)*kap+(((348:ℝ)/77)+((-36:ℝ)/77)*s)*lam0+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u0_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_1+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*z0):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j028 Base cU1 lam1
    rw [←hu1_3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j030:RightJet (fun e=>((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j008 j007) 2) ?_ ?_
    · ring
    · ring
  have j031:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*kap+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u0_1+u1_0):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
      have vp:0<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
      exact rightJet_tail_spread_right tr0 j030 vp
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/2)*g1+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*kap+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j030 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j030 Base cU0 lam0
    rw [←hu0_1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j032:RightJet (fun e=>((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (((1:ℝ)/2)*a0shift+((1:ℝ)/2)*a1shift+da+((1:ℝ)/2)*g3+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+u0_0):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j020 j021) 2) ?_ ?_
    · ring
    · ring
  have j033:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((29:ℝ)/7)+((-3:ℝ)/7)*s)*lam1+u1_1+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z1):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (z1):=by
      have T:=rightJet_spread_tie cpL j032
      rw [←hz1] at T
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rfl
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlC j032 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2)) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z1):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j032 Base cU1 lam1
    rw [←hu1_1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j034:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*kap+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u0_1+u1_0):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (spreadMixB s dq pL pC U1 lam1 e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
      have vp:0<(((-5:ℝ)/7)+((1:ℝ)/7)*s):=by linarith only [sl,su]
      exact rightJet_tail_spread_right tr0 j006 vp
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (spreadMixB s dq pL pC U1 lam1 e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*kap+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam1+u1_0):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j006 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j006 Base cU0 lam0
    rw [←hu0_1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j035:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((29:ℝ)/7)+((-3:ℝ)/7)*s)*lam1+u1_1+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z2):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (lowShiftMixA s da p p0 U0 lam0 e (0))) (((24:ℝ)/7)+((-2:ℝ)/7)*s) (z2):=by
      have T:=rightJet_spread_tie cpL j019
      rw [←hz2] at T
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rfl
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (lowShiftMixA s da p p0 U0 lam0 e (0))) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (dc):=by
      have hx:(((24:ℝ)/7)+((-2:ℝ)/7)*s)<jHi s:=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_left tlC j019 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (lowShiftMixA s da p p0 U0 lam0 e (0))) (((-5:ℝ)/7)+((1:ℝ)/7)*s) ((((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*z2):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j019 Base cU1 lam1
    rw [←hu1_1] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j036:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j034 j035) 2) ?_ ?_
    · ring
    · ring
  have j037:RightJet (fun e=>jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+g0+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    have T:=rightJet_jointD j036 cg
    rw [←hg0] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j038:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+((1:ℝ)/3)*g0+((1:ℝ)/6)*g1+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*z1+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*z2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j031 j033) j037) 3) ?_ ?_
    · ring
    · ring
  have j039:RightJet (fun e=>spreadMixC pH U2 lam2 e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (1:ℝ) (u2_3+z3):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (1:ℝ) (z3):=by
      have T:=rightJet_spread_tie cpH j038
      rw [←hz3] at T
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rfl
    have Base:RightJet (fun e=>spreadStage 1 pH e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (1:ℝ) (z3):=by
      exact L
    have T:=rightJet_mixStage j038 Base cU2 lam2
    rw [←hu2_3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j040:RightJet (fun e=>((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j011 j012) 2) ?_ ?_
    · ring
    · ring
  have j041:RightJet (fun e=>lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((83:ℝ)/11)+((-13:ℝ)/22)*s) (da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-317:ℝ)/77)+((47:ℝ)/154)*s)*kap+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam0+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+u0_3+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
    have ap:0<jLo s:=by unfold jLo;linarith only [sl,su]
    have N:RightJet (fun e=>spreadStage 0 p0 e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((317:ℝ)/77)+((-47:ℝ)/154)*s) ((((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
      have vp:0<(((317:ℝ)/77)+((-47:ℝ)/154)*s):=by linarith only [sl,su]
      exact rightJet_tail_spread_right tr0 j040 vp
    have Base:RightJet (fun e=>lowShiftStage s da p p0 e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)) (((83:ℝ)/11)+((-13:ℝ)/22)*s) (da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-1:ℝ)/22)+((1:ℝ)/11)*s)*dh+(((6:ℝ)/7)+((-1:ℝ)/14)*s)*dq+(((-317:ℝ)/77)+((47:ℝ)/154)*s)*kap+(((-240:ℝ)/77)+((47:ℝ)/154)*s)*lam1+(((-24:ℝ)/77)+((-3:ℝ)/154)*s)*lam2+((1:ℝ)/2)*u1_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+((1:ℝ)/2)*u2_2):=by
      refine rightJet_rebase (rightJet_lowShift s da ap hp pp j040 N) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j040 Base cU0 lam0
    rw [←hu0_3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j042:RightJet (fun e=>((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+dh+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j025 j024) 2) ?_ ?_
    · ring
    · ring
  have j043:RightJet (fun e=>spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) ((((-6:ℝ)/11)+((1:ℝ)/11)*s)*da+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((6:ℝ)/11)+((-1:ℝ)/11)*s)*kap+(((348:ℝ)/77)+((-36:ℝ)/77)*s)*lam0+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u0_2+u1_3+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_1+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*z4):=by
    have L:RightJet (fun e=>spreadStage (jLo s) pL e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (((1:ℝ)/2)*da+dh+((-1:ℝ)/2)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((5:ℝ)/7)+((-1:ℝ)/7)*s)*lam2+((1:ℝ)/2)*u0_2+((1:ℝ)/2)*u2_0+((1:ℝ)/2)*u2_1):=by
      have hx:jLo s<(((19:ℝ)/7)+((-1:ℝ)/7)*s):=by first | (simp only [jLo,jHi] <;> linarith only [sl,su]) | linarith only [sl,su]
      have T:=rightJet_tail_spread_right trL j042 hx
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · ring
    have U:RightJet (fun e=>spreadStage (jHi s) pC e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) (z4):=by
      have T:=rightJet_spread_tie cpC j042
      rw [←hz4] at T
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rfl
    have Base:RightJet (fun e=>spreadStageB s dq pL pC e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2)) (((19:ℝ)/7)+((-1:ℝ)/7)*s) ((((-6:ℝ)/11)+((1:ℝ)/11)*s)*da+(((-12:ℝ)/11)+((2:ℝ)/11)*s)*dh+(((6:ℝ)/11)+((-1:ℝ)/11)*s)*kap+(((348:ℝ)/77)+((-36:ℝ)/77)*s)*lam0+(((-24:ℝ)/7)+((2:ℝ)/7)*s)*lam2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u0_2+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_0+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*u2_1+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*z4):=by
      refine rightJet_rebase (rightJet_spreadB s dq L U) ?_ ?_
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
      · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    have T:=rightJet_mixStage j042 Base cU1 lam1
    rw [←hu1_3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j044:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2) (1:ℝ) (((1:ℝ)/2)*da+(((23:ℝ)/11)+((-2:ℝ)/11)*s)*dc+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*dl+(((-5:ℝ)/7)+((1:ℝ)/7)*s)*dq+(((5:ℝ)/14)+((-1:ℝ)/14)*s)*kap+(((-12:ℝ)/7)+((1:ℝ)/7)*s)*lam0+(((17:ℝ)/7)+((-2:ℝ)/7)*s)*lam1+((1:ℝ)/2)*u0_1+((1:ℝ)/2)*u1_0+((1:ℝ)/2)*u1_1+(((-6:ℝ)/11)+((1:ℝ)/11)*s)*z2):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add j034 j035) 2) ?_ ?_
    · ring
    · ring
  have j045:RightJet (fun e=>spreadMixC pH U2 lam2 e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)) (1:ℝ) (u2_3+z5):=by
    have L:RightJet (fun e=>spreadStage ((1:ℝ)) pH e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)) (1:ℝ) (z5):=by
      have T:=rightJet_spread_tie cpH j044
      rw [←hz5] at T
      refine rightJet_rebase T ?_ ?_
      · first | (simp only [jLo,jHi] <;> ring) | ring
      · rfl
    have Base:RightJet (fun e=>spreadStage 1 pH e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)) (1:ℝ) (z5):=by
      exact L
    have T:=rightJet_mixStage j044 Base cU2 lam2
    rw [←hu2_3] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j046:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((-25:ℝ)/66)+((1:ℝ)/11)*s)*dh+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+(((-25:ℝ)/21)+((1:ℝ)/14)*s)*kap+(((4:ℝ)/11)+((-2:ℝ)/33)*s)*lam0+(((-80:ℝ)/77)+((47:ℝ)/462)*s)*lam1+(((-96:ℝ)/77)+((41:ℝ)/462)*s)*lam2+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u0_2+((1:ℝ)/3)*u0_3+((1:ℝ)/6)*u1_2+((1:ℝ)/3)*u1_3+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*u2_0+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u2_1+((1:ℝ)/6)*u2_2+((1:ℝ)/3)*u2_3+(((23:ℝ)/33)+((-2:ℝ)/33)*s)*z4+((1:ℝ)/3)*z5):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add j041 j043) j045) 3) ?_ ?_
    · ring
    · ring
  have j047:RightJet (fun e=>jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((-25:ℝ)/66)+((1:ℝ)/11)*s)*dh+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+g5+(((-25:ℝ)/21)+((1:ℝ)/14)*s)*kap+(((4:ℝ)/11)+((-2:ℝ)/33)*s)*lam0+(((-80:ℝ)/77)+((47:ℝ)/462)*s)*lam1+(((-96:ℝ)/77)+((41:ℝ)/462)*s)*lam2+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u0_2+((1:ℝ)/3)*u0_3+((1:ℝ)/6)*u1_2+((1:ℝ)/3)*u1_3+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*u2_0+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u2_1+((1:ℝ)/6)*u2_2+((1:ℝ)/3)*u2_3+(((23:ℝ)/33)+((-2:ℝ)/33)*s)*z4+((1:ℝ)/3)*z5):=by
    have T:=rightJet_jointD j046 cg
    rw [←hg5] at T
    refine rightJet_rebase T ?_ ?_
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
    · first | (simp only [jLo,jHi,jQ,highShiftStage] <;> ring_nf <;> try rw [hr] <;> ring) | (ring_nf <;> try rw [hr] <;> ring)
  have j048:RightJet (fun e=>((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0))))/2))+(jointStageD g e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2)))/3))+(spreadMixB s dq pL pC U1 lam1 e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixC pH U2 lam2 e (jointStageD g e (0)))+(jointStageD g e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3))+(spreadMixC pH U2 lam2 e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0))))/2))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3))+(jointStageD g e (((lowShiftMixA s da p p0 U0 lam0 e (((spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))/2))+(spreadMixB s dq pL pC U1 lam1 e (((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0))))/2))+(spreadMixC pH U2 lam2 e (((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))/2)))/3)))/4) (((289:ℝ)/77)+((-113:ℝ)/462)*s) ((((5:ℝ)/33)+((1:ℝ)/33)*s)*da+(((23:ℝ)/66)+((-1:ℝ)/33)*s)*dc+(((-25:ℝ)/66)+((1:ℝ)/11)*s)*dh+(((2:ℝ)/7)+((-1:ℝ)/42)*s)*dq+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g0+((1:ℝ)/12)*g2+(((-1:ℝ)/11)+((1:ℝ)/66)*s)*g4+((1:ℝ)/4)*g5+(((-25:ℝ)/21)+((1:ℝ)/14)*s)*kap+(((4:ℝ)/11)+((-2:ℝ)/33)*s)*lam0+(((-80:ℝ)/77)+((47:ℝ)/462)*s)*lam1+(((-96:ℝ)/77)+((41:ℝ)/462)*s)*lam2+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u0_2+((1:ℝ)/3)*u0_3+((1:ℝ)/6)*u1_2+((1:ℝ)/3)*u1_3+(((-4:ℝ)/11)+((2:ℝ)/33)*s)*u2_0+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u2_1+((1:ℝ)/6)*u2_2+((1:ℝ)/3)*u2_3+(((23:ℝ)/44)+((-1:ℝ)/22)*s)*z0+((1:ℝ)/4)*z3+(((23:ℝ)/132)+((-1:ℝ)/66)*s)*z4+((1:ℝ)/12)*z5):=by
    refine rightJet_rebase (rightJet_div_const (rightJet_add (rightJet_add (rightJet_add j016 j029) j039) j047) 4) ?_ ?_
    · ring
    · ring
  simpa only [h4F,hF,avgF,pairF] using j048
#print axioms fourth_low_shift_hidden_jet
end
end OrderValue
