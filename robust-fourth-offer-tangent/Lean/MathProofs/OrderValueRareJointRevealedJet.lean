import MathProofs.OrderValueRareJointRevealedJet0
import MathProofs.OrderValueRareJointRevealedJet1
import MathProofs.OrderValueRareJointRevealedJet2
import MathProofs.OrderValueRareJointRevealedJet3
import MathProofs.OrderValueFourOfferCompression
namespace OrderValue
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
theorem fourth_joint_rare_revealed_jet (s:ℝ)(hr:s^2=102)(sl:(10099504938:ℝ)/10^9≤s)(su:s≤(10099504939:ℝ)/10^9)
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
    RightJet (fun e=>r4F (jointStageARare s da e) (jointStageB s dl dc dq e) (jointStageC e) (jointStageD g e)) (((391:ℝ)/77)+((-57:ℝ)/154)*s) (((2:ℝ)/3)*da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*dl+(((19:ℝ)/42)+((-1:ℝ)/42)*s)*dq+(((3:ℝ)/88)+((1:ℝ)/66)*s)*g0+((1:ℝ)/24)*g1+((1:ℝ)/12)*g4+((1:ℝ)/12)*g6+((1:ℝ)/8)*g7+((1:ℝ)/24)*g8):=by
  have J0:=fourth_joint_rare_revealed_block0 s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have J1:=fourth_joint_rare_revealed_block1 s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have J2:=fourth_joint_rare_revealed_block2 s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have J3:=fourth_joint_rare_revealed_block3 s hr sl su g cg gz da dl dc dq g3 g1 g0 g2 g6 g4 g5 g7 g8 z0 z1 z2 z3 z4 z5 z6 z7 hg3 hg1 hg0 hg2 hg6 hg4 hg5 hg7 hg8 hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  have R:=(rightJet_div_const (rightJet_add (rightJet_add (rightJet_add J0 J1) J2) J3) 24)
  have W:RightJet (fun e=>(((jointStageARare s da e (jointStageB s dl dc dq e (jointStageC e (jointStageD g e (0)))))+(jointStageARare s da e (jointStageB s dl dc dq e (jointStageD g e (jointStageC e (0)))))+(jointStageARare s da e (jointStageC e (jointStageB s dl dc dq e (jointStageD g e (0)))))+(jointStageARare s da e (jointStageC e (jointStageD g e (jointStageB s dl dc dq e (0)))))+(jointStageARare s da e (jointStageD g e (jointStageB s dl dc dq e (jointStageC e (0)))))+(jointStageARare s da e (jointStageD g e (jointStageC e (jointStageB s dl dc dq e (0))))))+((jointStageB s dl dc dq e (jointStageARare s da e (jointStageC e (jointStageD g e (0)))))+(jointStageB s dl dc dq e (jointStageARare s da e (jointStageD g e (jointStageC e (0)))))+(jointStageB s dl dc dq e (jointStageC e (jointStageARare s da e (jointStageD g e (0)))))+(jointStageB s dl dc dq e (jointStageC e (jointStageD g e (jointStageARare s da e (0)))))+(jointStageB s dl dc dq e (jointStageD g e (jointStageARare s da e (jointStageC e (0)))))+(jointStageB s dl dc dq e (jointStageD g e (jointStageC e (jointStageARare s da e (0))))))+((jointStageC e (jointStageARare s da e (jointStageB s dl dc dq e (jointStageD g e (0)))))+(jointStageC e (jointStageARare s da e (jointStageD g e (jointStageB s dl dc dq e (0)))))+(jointStageC e (jointStageB s dl dc dq e (jointStageARare s da e (jointStageD g e (0)))))+(jointStageC e (jointStageB s dl dc dq e (jointStageD g e (jointStageARare s da e (0)))))+(jointStageC e (jointStageD g e (jointStageARare s da e (jointStageB s dl dc dq e (0)))))+(jointStageC e (jointStageD g e (jointStageB s dl dc dq e (jointStageARare s da e (0))))))+((jointStageD g e (jointStageARare s da e (jointStageB s dl dc dq e (jointStageC e (0)))))+(jointStageD g e (jointStageARare s da e (jointStageC e (jointStageB s dl dc dq e (0)))))+(jointStageD g e (jointStageB s dl dc dq e (jointStageARare s da e (jointStageC e (0)))))+(jointStageD g e (jointStageB s dl dc dq e (jointStageC e (jointStageARare s da e (0)))))+(jointStageD g e (jointStageC e (jointStageARare s da e (jointStageB s dl dc dq e (0)))))+(jointStageD g e (jointStageC e (jointStageB s dl dc dq e (jointStageARare s da e (0)))))))/24) (((391:ℝ)/77)+((-57:ℝ)/154)*s) (((2:ℝ)/3)*da+(((23:ℝ)/22)+((-1:ℝ)/11)*s)*dc+(((-2:ℝ)/11)+((1:ℝ)/33)*s)*dl+(((19:ℝ)/42)+((-1:ℝ)/42)*s)*dq+(((3:ℝ)/88)+((1:ℝ)/66)*s)*g0+((1:ℝ)/24)*g1+((1:ℝ)/12)*g4+((1:ℝ)/12)*g6+((1:ℝ)/8)*g7+((1:ℝ)/24)*g8):=by
    refine rightJet_rebase R ?_ ?_
    · ring
    · ring
  unfold r4F pairF
  convert W using 1
  funext e
  ring
#print axioms fourth_joint_rare_revealed_jet
end
end OrderValue
