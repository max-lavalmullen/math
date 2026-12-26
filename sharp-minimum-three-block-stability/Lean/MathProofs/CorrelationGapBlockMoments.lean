import MathProofs.CorrelationGapBlockCoverage
namespace MathProofs.CorrelationGapBlock
open Finset hiding expect
open MathProofs.CorrelationGapFinite
noncomputable section
set_option maxHeartbeats 1500000
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J]

theorem expect_fn_add (q:Law I)(f g:Bundle I→ℝ):
    expect q (fun S=>f S+g S)=expect q f+expect q g:=by
  simp [expect,mul_add,sum_add_distrib]
theorem expect_fn_sub (q:Law I)(f g:Bundle I→ℝ):
    expect q (fun S=>f S-g S)=expect q f-expect q g:=by
  simp [expect,mul_sub,sum_sub_distrib]
theorem expect_fn_scale (q:Law I)(a:ℝ)(f:Bundle I→ℝ):
    expect q (fun S=>a*f S)=a*expect q f:=by
  unfold expect
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring
theorem expect_fn_sum (q:Law I)(f:J→Bundle I→ℝ):
    expect q (fun S=>∑ j,f j S)=∑ j,expect q (f j):=by
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
theorem expect_fn_const (q:Law I)(x:I→ℝ)(hp:HasMarginals q x)(a:ℝ):
    expect q (fun _=>a)=a:=by
  unfold expect
  rw [←sum_mul,hp.mass,one_mul]

/-- Covariance of two membership bits under pairwise independence. -/
theorem centered_bit_covariance (q:Law I)(p:ℝ)(hq:IsPI q (fun _=>p))(a b:I):
    expect q (fun S=>(bit (S a)-p)*(bit (S b)-p))=if a=b then p*(1-p) else 0:=by
  have E:expect q (fun S=>bit (S a)*bit (S b))=if a=b then p else p^2:=by
    simp_rw [bit_product]
    by_cases H:a=b
    · subst b
      rw [if_pos rfl]
      simp_rw [Bool.and_self]
      exact hq.first a
    · rw [if_neg H,pow_two]
      exact hq.pair a b H
  have A:expect q (fun S=>bit (S a))=p:=hq.first a
  have B:expect q (fun S=>bit (S b))=p:=hq.first b
  rw [show (fun S:Bundle I=>(bit (S a)-p)*(bit (S b)-p))=
      (fun S=>bit (S a)*bit (S b)-p*bit (S a)-p*bit (S b)+p^2) by funext S;ring,
    expect_fn_add,expect_fn_sub,expect_fn_sub,expect_fn_scale,expect_fn_scale,
    expect_fn_const q _ hq.toHasMarginals,E,A,B]
  split <;> ring

theorem occupancy_center {m l:ℕ}(hl:0<l)(S:Bundle (Ground m l))(i:Fin m)(p:ℝ):
    occupancy S i-p=(∑ j:Fin l,(bit (S (i,j))-p))/(l:ℝ):=by
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  unfold occupancy
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp [lp.ne'] <;> ring

theorem occupancy_mean {m l:ℕ}(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (hq:IsPI q (fun _=>p))(i:Fin m):
    expect q (fun S=>occupancy S i)=p:=by
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  unfold occupancy
  simp_rw [div_eq_mul_inv,mul_comm _ (l:ℝ)⁻¹]
  rw [expect_fn_scale,expect_fn_sum]
  have E:∀ j:Fin l,expect q (fun S=>bit (S (i,j)))=p:=fun j=>hq.first (i,j)
  simp_rw [E]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp [lp.ne'] <;> ring

theorem occupancy_covariance {m l:ℕ}(hl:0<l)(q:Law (Ground m l))(p:ℝ)
    (hq:IsPI q (fun _=>p))(i k:Fin m):
    expect q (fun S=>(occupancy S i-p)*(occupancy S k-p))=
      if i=k then p*(1-p)/(l:ℝ) else 0:=by
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  rw [show (fun S=>(occupancy S i-p)*(occupancy S k-p))=
      (fun S=>(1/(l:ℝ)^2)*∑ a:Fin l,∑ b:Fin l,(bit (S (i,a))-p)*(bit (S (k,b))-p)) by
    funext S
    rw [occupancy_center hl,occupancy_center hl,div_mul_div_comm]
    have H:(∑ a:Fin l,(bit (S (i,a))-p))*(∑ b:Fin l,(bit (S (k,b))-p))=
        ∑ a:Fin l,∑ b:Fin l,(bit (S (i,a))-p)*(bit (S (k,b))-p):=by
      rw [sum_mul]
      simp_rw [mul_sum]
    rw [H,pow_two]
    ring]
  rw [expect_fn_scale,expect_fn_sum]
  simp_rw [expect_fn_sum,centered_bit_covariance q p hq]
  by_cases H:i=k
  · subst k
    simp [lp.ne',pow_two]
    field_simp [lp.ne'] <;> ring
  · simp [H]

#print axioms centered_bit_covariance
#print axioms occupancy_mean
#print axioms occupancy_covariance
end
end MathProofs.CorrelationGapBlock
