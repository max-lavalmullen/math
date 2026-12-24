import MathProofs.OrderValueRightJet
import Mathlib.Data.Real.Sqrt
namespace OrderValue
noncomputable section

def jLo (s:ℝ):ℝ:=((24:ℝ)/7)+((-2:ℝ)/7)*s
def jHi (s:ℝ):ℝ:=((19:ℝ)/7)+((-1:ℝ)/7)*s
def jQ (s:ℝ):ℝ:=((23:ℝ)/11)+((-2:ℝ)/11)*s
def jointStageA (s da e t:ℝ):ℝ:=jLo s+e*da+t
def jointStageB (s dl dc dq e t:ℝ):ℝ:=
  (1-(jQ s+e*dq))*max (jLo s+e*dl) t+(jQ s+e*dq)*max (jHi s+e*dc) t
def jointStageC (_e t:ℝ):ℝ:=max 1 t
def jointStageD (g:ℝ→ℝ)(e t:ℝ):ℝ:=t+e*g t

theorem rightJet_jointA {f:ℝ→ℝ}{v d:ℝ}(s da:ℝ)(hf:RightJet f v d):
    RightJet (fun e=>jointStageA s da e (f e)) (jLo s+v) (da+d):=by
  exact rightJet_add (rightJet_affine _ _) hf

theorem rightJet_jointB {f:ℝ→ℝ}{x y dx dy:ℝ}(s dl dc dq:ℝ)
    (hl:RightJet (fun e=>max (jLo s+e*dl) (f e)) x dx)
    (hc:RightJet (fun e=>max (jHi s+e*dc) (f e)) y dy):
    RightJet (fun e=>jointStageB s dl dc dq e (f e))
      ((1-jQ s)*x+jQ s*y)
      ((-dq)*x+(1-jQ s)*dx+dq*y+jQ s*dy):=by
  have P:=rightJet_affine (jQ s) dq
  have Q:=rightJet_sub (rightJet_const 1) P
  have R:=rightJet_add (rightJet_mul Q hl) (rightJet_mul P hc)
  simpa only [zero_sub,add_assoc] using R

theorem rightJet_jointD {f g:ℝ→ℝ}{v d:ℝ}(hf:RightJet f v d)(hg:Continuous g):
    RightJet (fun e=>jointStageD g e (f e)) v (d+g v):=
  rightJet_small_stage hf hg

theorem rightJet_rebase {f:ℝ→ℝ}{v d w b:ℝ}(h:RightJet f v d)(hv:v=w)(hd:d=b):RightJet f w b:=by subst w;subst b;exact h

#print axioms rightJet_jointB
end
end OrderValue
