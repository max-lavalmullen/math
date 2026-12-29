import Mathlib
namespace MathProofs.TwoSureAffineEnvelope
open Finset MeasureTheory intervalIntegral Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 0

def betaWeight (k j:ℕ):ℝ:=(k.factorial:ℝ)*(j.factorial:ℝ)/((k+j+1).factorial:ℝ)

theorem betaWeight_pos (k j:ℕ):0<betaWeight k j:=by
  unfold betaWeight
  positivity

theorem betaWeight_symm (k j:ℕ):betaWeight k j=betaWeight j k:=by
  unfold betaWeight
  rw [Nat.add_comm k j,mul_comm (k.factorial:ℝ)]

/-- Exact factorial weights for uniformly random labelled orders. -/
theorem betaWeight_integral (k j:ℕ):
    (∫ p in (0:ℝ)..1,p^k*(1-p)^j)=betaWeight k j:=by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero,mul_one,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _)]
    unfold betaWeight
    simp only [Nat.factorial_zero,Nat.cast_one,mul_one,Nat.add_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
    have K:(k.factorial:ℝ)≠0:=by positivity
    have H:(k:ℝ)+1≠0:=by positivity
    field_simp [K,H]
  | succ j ih =>
    let f:ℝ→ℝ:=fun p=>p^(k+1)*(1-p)^(j+1)
    let df:ℝ→ℝ:=fun p=>
      ((k:ℝ)+1)*(p^k*(1-p)^(j+1))-((j:ℝ)+1)*(p^(k+1)*(1-p)^j)
    have D (p:ℝ):HasDerivAt f (df p) p:=by
      have A:HasDerivAt (fun x:ℝ=>x^(k+1)) (((k:ℝ)+1)*p^k) p:=by
        convert (hasDerivAt_id p).pow (k+1) using 1 <;> simp [Nat.cast_add]
      have B:HasDerivAt (fun x:ℝ=>(1-x)^(j+1)) (-((j:ℝ)+1)*(1-p)^j) p:=by
        convert ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p)).pow (j+1) using 1 <;> simp [Nat.cast_add] <;> ring
      convert A.mul B using 1 <;> dsimp [f,df] <;> ring
    have C:Continuous df:=by unfold df;fun_prop
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=0) (b:=1) (fun p _=>D p) (C.intervalIntegrable 0 1)
    have F:f 1-f 0=0:=by simp [f]
    rw [F] at E
    unfold df at E
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous (fun p:ℝ=>((k:ℝ)+1)*(p^k*(1-p)^(j+1)))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous (fun p:ℝ=>((j:ℝ)+1)*(p^(k+1)*(1-p)^j))).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ih (k+1)] at E
    have K:(k:ℝ)+1>0:=by positivity
    have B:((k:ℝ)+1)*betaWeight k (j+1)=((j:ℝ)+1)*betaWeight (k+1) j:=by
      unfold betaWeight
      have N:k+(j+1)+1=(k+1)+j+1:=by omega
      rw [N]
      simp only [Nat.factorial_succ j,Nat.factorial_succ k,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
    have X:((k:ℝ)+1)*((∫ p in (0:ℝ)..1,p^k*(1-p)^(j+1))-betaWeight k (j+1))=0:=by linarith only [E,B]
    rcases mul_eq_zero.mp X with Z|Z
    · linarith
    · exact sub_eq_zero.mp Z

theorem first_sure_weight (k j:ℕ):
    (∫ p in (0:ℝ)..1,2*p*(p^k*(1-p)^j))=2*betaWeight (k+1) j:=by
  have E:(fun p:ℝ=>2*p*(p^k*(1-p)^j))=(fun p=>2*(p^(k+1)*(1-p)^j)):=by
    funext p
    rw [pow_succ]
    ring
  rw [E,intervalIntegral.integral_const_mul,betaWeight_integral]

#print axioms betaWeight_integral
#print axioms first_sure_weight
#print axioms betaWeight_pos
#print axioms betaWeight_symm
end
end MathProofs.TwoSureAffineEnvelope
