import MathProofs.CorrelationGapBlockThreeSecondLoss
namespace MathProofs.CorrelationGapBlockThreeExactDual
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapBlockThreeSharp
open MathProofs.CorrelationGapBlockThreeLattice
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def a (t δ:ℝ):ℝ:=6/7+δ*t
def sqA (t δ:ℝ):ℝ:=(a t δ-1/3)^2+2/9
def crossA (t δ:ℝ):ℝ:=1/3-(2/3)*a t δ

def k0 (r:Fin 3)(t:ℝ):ℝ:=q3 (highOffset r)-t*product3 (highOffset r)
def kg (r:Fin 3)(t:ℝ):ℝ:= -t*sq3 (highOffset r)
def kh (r:Fin 3)(t:ℝ):ℝ:= -t*cross3 (highOffset r)
def s0 (r:Fin 3)(t:ℝ):ℝ:=q3 (highOffset r)-q3 (lowOffset r)+
    t*(product3 (lowOffset r)-product3 (highOffset r))
def sg (r:Fin 3)(t:ℝ):ℝ:=t*(sq3 (lowOffset r)-sq3 (highOffset r))
def sh (r:Fin 3)(t:ℝ):ℝ:=t*(cross3 (lowOffset r)-cross3 (highOffset r))

def B0 (r:Fin 3)(t:ℝ):ℝ:=t*k0 r t+2*s0 r t
def Bg (r:Fin 3)(t:ℝ):ℝ:=t*kg r t+2*sg r t+4/3
def Bh (r:Fin 3)(t:ℝ):ℝ:=t*kh r t+2*sh r t+4/3
def A0 (r:Fin 3)(t δ:ℝ):ℝ:=t*k0 r t+(a t δ-1)*s0 r t-(49/324)*δ^2*t
def Ag (r:Fin 3)(t δ:ℝ):ℝ:=t*kg r t+(a t δ-1)*sg r t+sqA t δ
def Ah (r:Fin 3)(t δ:ℝ):ℝ:=t*kh r t+(a t δ-1)*sh r t+crossA t δ
def determinant (r:Fin 3)(t δ:ℝ):ℝ:=Bg r t*Ah r t δ-Bh r t*Ag r t δ

def g (r:Fin 3)(t δ:ℝ):ℝ:=(-B0 r t*Ah r t δ+Bh r t*A0 r t δ)/determinant r t δ
def h (r:Fin 3)(t δ:ℝ):ℝ:=(-Bg r t*A0 r t δ+B0 r t*Ag r t δ)/determinant r t δ
def k (r:Fin 3)(t δ:ℝ):ℝ:=k0 r t+kg r t*g r t δ+kh r t*h r t δ
def s (r:Fin 3)(t δ:ℝ):ℝ:=s0 r t+sg r t*g r t δ+sh r t*h r t δ

def residual (r:Fin 3)(t δ:ℝ)(x:Fin 3→ℝ):ℝ:=
  p3 x-(t^2*k r t δ+t*s r t δ*sum3 x+t*g r t δ*sq3 x+t*h r t δ*cross3 x)

theorem solve_B (r:Fin 3)(t δ:ℝ)(hd:determinant r t δ≠0):
    Bg r t*g r t δ+Bh r t*h r t δ= -B0 r t:=by
  unfold g h
  field_simp [hd]
  unfold determinant
  ring

theorem solve_A (r:Fin 3)(t δ:ℝ)(hd:determinant r t δ≠0):
    Ag r t δ*g r t δ+Ah r t δ*h r t δ= -A0 r t δ:=by
  unfold g h
  field_simp [hd]
  unfold determinant
  ring

theorem low_sum (r:Fin 3):sum3 (lowOffset r)= -1:=by
  fin_cases r <;> simp [sum3,lowOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num

theorem high_sum (r:Fin 3):sum3 (highOffset r)=0:=by
  fin_cases r <;> simp [sum3,highOffset,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num

theorem sum3_scale (t:ℝ)(x:Fin 3→ℝ):sum3 (fun i=>t*x i)=t*sum3 x:=by unfold sum3;ring
theorem sq3_scale (t:ℝ)(x:Fin 3→ℝ):sq3 (fun i=>t*x i)=t^2*sq3 x:=by unfold sq3;ring
theorem cross3_scale (t:ℝ)(x:Fin 3→ℝ):cross3 (fun i=>t*x i)=t^2*cross3 x:=by unfold cross3;ring

theorem residual_low_zero (r:Fin 3)(t δ:ℝ):
    residual r t δ (fun i=>t*lowOffset r i)=0:=by
  unfold residual
  rw [p3_scale,sum3_scale,sq3_scale,cross3_scale,low_sum]
  unfold k s k0 kg kh s0 sg sh
  ring

theorem residual_high_zero (r:Fin 3)(t δ:ℝ):
    residual r t δ (fun i=>t*highOffset r i)=0:=by
  unfold residual
  rw [p3_scale,sum3_scale,sq3_scale,cross3_scale,high_sum]
  unfold k k0 kg kh
  ring

theorem full_contact_zero (r:Fin 3)(t δ:ℝ)(hd:determinant r t δ≠0):
    residual r t δ ![2/3,2/3,2/3]=0:=by
  have E:=solve_B r t δ hd
  unfold Bg Bh B0 at E
  have F:=congrArg (fun z:ℝ=>t*z) E
  unfold residual
  rw [p3_full]
  unfold sum3 sq3 cross3 k s
  simp [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  nlinarith only [F]

theorem active_contact_zero (r:Fin 3)(t δ:ℝ)(hd:determinant r t δ≠0):
    residual r t δ ![a t δ-1/3,-1/3,-1/3]=0:=by
  have E:=solve_A r t δ hd
  unfold Ag Ah A0 at E
  have F:=congrArg (fun z:ℝ=>t*z) E
  unfold residual
  rw [p3_rare]
  unfold sum3 sq3 cross3 k s
  simp [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  unfold sqA crossA a at F
  unfold a
  nlinarith only [F]

theorem determinant_limit (r:Fin 3)(δ:ℝ):determinant r 0 δ= -48/49:=by
  norm_num [determinant,Bg,Bh,Ag,Ah,kg,kh,sg,sh,a,sqA,crossA]

theorem dual_values_limit (r:Fin 3)(δ:ℝ):
    k r 0 δ=residueIntercept r.val ∧ s r 0 δ=residueSlope r.val ∧
      g r 0 δ= -(7*residueSlope r.val)/24 ∧ h r 0 δ= -(29*residueSlope r.val)/24:=by
  fin_cases r <;>
  simp [k,s,g,h,k0,kg,kh,s0,sg,sh,A0,B0,Ag,Ah,Bg,Bh,determinant,a,sqA,crossA,
    q3,Q,product3,sq3,cross3,lowOffset,highOffset,residueIntercept,residueSlope,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> norm_num

#print axioms residual_low_zero
#print axioms residual_high_zero
#print axioms full_contact_zero
#print axioms active_contact_zero
#print axioms dual_values_limit
end
end MathProofs.CorrelationGapBlockThreeExactDual
