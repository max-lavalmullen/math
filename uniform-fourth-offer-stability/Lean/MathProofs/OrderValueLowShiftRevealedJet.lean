import MathProofs.OrderValueLowShiftRevealedJet0
import MathProofs.OrderValueLowShiftRevealedJet1
import MathProofs.OrderValueLowShiftRevealedJet2
import MathProofs.OrderValueLowShiftRevealedJet3
import MathProofs.OrderValueFourOfferCompression
namespace OrderValue
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
theorem fourth_low_shift_revealed_jet (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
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
    RightJet (fun e=>r4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)) (((391:ℝ)/77)+((-57:ℝ)/154)*s) (((2:ℝ)/3)*da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((3:ℝ)/22)+((2:ℝ)/33)*s)*dh+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*dl+(((19:ℝ)/42)+((-1:ℝ)/42)*s)*dq+(((3:ℝ)/88)+((1:ℝ)/66)*s)*g0+((1:ℝ)/24)*g1+((1:ℝ)/12)*g4+((1:ℝ)/12)*g6+((1:ℝ)/8)*g7+((1:ℝ)/24)*g8+(((-328:ℝ)/231)+((6:ℝ)/77)*s)*kap+(((-16:ℝ)/7)+((4:ℝ)/21)*s)*lam0+(((-905:ℝ)/462)+((83:ℝ)/462)*s)*lam1+(((-79:ℝ)/42)+((1:ℝ)/7)*s)*lam2+((1:ℝ)/6)*u0_1+((1:ℝ)/3)*u0_2+((1:ℝ)/6)*u0_4+((1:ℝ)/6)*u1_0+((1:ℝ)/3)*u1_2+((1:ℝ)/6)*u1_4+(((-1:ℝ)/66)+((1:ℝ)/33)*s)*u2_0+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u2_1+((1:ℝ)/3)*u2_2+((1:ℝ)/6)*u2_4):=by
  have J0:=fourth_low_shift_revealed_block0 s hr sl su g U0 U1 U2 pL pC pH p p0 cg gz cpL cpC cpH cp0 tr0 cU0 cU1 cU2 da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hp pp ha0 ha1 tlL trL tlC trC tlH trH hu0_0 hu0_1 hu0_2 hu0_3 hu0_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have J1:=fourth_low_shift_revealed_block1 s hr sl su g U0 U1 U2 pL pC pH p p0 cg gz cpL cpC cpH cp0 tr0 cU0 cU1 cU2 da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hp pp ha0 ha1 tlL trL tlC trC tlH trH hu0_0 hu0_1 hu0_2 hu0_3 hu0_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have J2:=fourth_low_shift_revealed_block2 s hr sl su g U0 U1 U2 pL pC pH p p0 cg gz cpL cpC cpH cp0 tr0 cU0 cU1 cU2 da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hp pp ha0 ha1 tlL trL tlC trC tlH trH hu0_0 hu0_1 hu0_2 hu0_3 hu0_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have J3:=fourth_low_shift_revealed_block3 s hr sl su g U0 U1 U2 pL pC pH p p0 cg gz cpL cpC cpH cp0 tr0 cU0 cU1 cU2 da dl dc dq dh kap a0shift a1shift lam0 lam1 lam2 u0_0 u0_1 u0_2 u0_3 u0_4 u1_0 u1_1 u1_2 u1_3 u1_4 u2_0 u2_1 u2_2 u2_3 u2_4 g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hp pp ha0 ha1 tlL trL tlC trC tlH trH hu0_0 hu0_1 hu0_2 hu0_3 hu0_4 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have R:=(rightJet_div_const (rightJet_add (rightJet_add (rightJet_add J0 J1) J2) J3) 24)
  have W:RightJet (fun e=>(((lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (jointStageD g e (0)))))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (spreadMixC pH U2 lam2 e (0)))))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))))+(lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))))+(lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0))))))+((spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (jointStageD g e (0)))))+(spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (spreadMixC pH U2 lam2 e (0)))))+(spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0)))))+(spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))))+(spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0))))))+((spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (0)))))+(spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (0)))))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (jointStageD g e (0)))))+(spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (0)))))+(spreadMixC pH U2 lam2 e (jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))))+(spreadMixC pH U2 lam2 e (jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0))))))+((jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (0)))))+(jointStageD g e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (0)))))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixC pH U2 lam2 e (0)))))+(jointStageD g e (spreadMixB s dq pL pC U1 lam1 e (spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (0)))))+(jointStageD g e (spreadMixC pH U2 lam2 e (lowShiftMixA s da p p0 U0 lam0 e (spreadMixB s dq pL pC U1 lam1 e (0)))))+(jointStageD g e (spreadMixC pH U2 lam2 e (spreadMixB s dq pL pC U1 lam1 e (lowShiftMixA s da p p0 U0 lam0 e (0)))))))/24) (((391:ℝ)/77)+((-57:ℝ)/154)*s) (((2:ℝ)/3)*da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((3:ℝ)/22)+((2:ℝ)/33)*s)*dh+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*dl+(((19:ℝ)/42)+((-1:ℝ)/42)*s)*dq+(((3:ℝ)/88)+((1:ℝ)/66)*s)*g0+((1:ℝ)/24)*g1+((1:ℝ)/12)*g4+((1:ℝ)/12)*g6+((1:ℝ)/8)*g7+((1:ℝ)/24)*g8+(((-328:ℝ)/231)+((6:ℝ)/77)*s)*kap+(((-16:ℝ)/7)+((4:ℝ)/21)*s)*lam0+(((-905:ℝ)/462)+((83:ℝ)/462)*s)*lam1+(((-79:ℝ)/42)+((1:ℝ)/7)*s)*lam2+((1:ℝ)/6)*u0_1+((1:ℝ)/3)*u0_2+((1:ℝ)/6)*u0_4+((1:ℝ)/6)*u1_0+((1:ℝ)/3)*u1_2+((1:ℝ)/6)*u1_4+(((-1:ℝ)/66)+((1:ℝ)/33)*s)*u2_0+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*u2_1+((1:ℝ)/3)*u2_2+((1:ℝ)/6)*u2_4):=by
    refine rightJet_rebase R ?_ ?_
    · ring
    · ring
  unfold r4F pairF
  convert W using 1
  funext e
  ring
#print axioms fourth_low_shift_revealed_jet
end
end OrderValue
