import MathProofs.OrderValueActiveSecondOrder.FourthOrderHypergeomRatio
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

theorem iidHit_jensen {ι:Type*}(U:Finset ι)(w x:ι→ℝ)(j:ℕ)
    (w0:∀ i∈U,0≤w i)(w1:∑ i∈U,w i=1)(x1:∀ i∈U,x i≤1):
    (∑ i∈U,w i*iidHit (x i) j)≤ iidHit (∑ i∈U,w i*x i) j:=by
  have H: (∑ i∈U,w i*(1-x i))^j≤∑ i∈U,w i*(1-x i)^j:=
    (convexOn_pow (𝕜:=ℝ) j).map_sum_le w0 w1 (fun i hi=>sub_nonneg.mpr (x1 i hi))
  have E:(∑ i∈U,w i*(1-x i))=1-∑ i∈U,w i*x i:=by simp_rw [mul_sub,mul_one];rw [sum_sub_distrib,w1]
  rw [E] at H
  unfold iidHit
  simp_rw [mul_sub,mul_one]
  rw [sum_sub_distrib,w1]
  linarith

/-- Layer-weight mixture bound: the early rank expectation is controlled
by the mean and the late rank expectation, not by the full maximum. -/
theorem hypergeom_layer_jensen {ι:Type*}(U:Finset ι)(d:ι→ℝ)(l:ι→ℕ)
    (m t j n:ℕ)(tm:t≤m)(jm:j<m)(nt:2*n≤t)(np:0<n)
    (d0:∀ i∈U,0≤d i)(lm:∀ i∈U,l i<m)
    (P:ℝ)(Pp:0<P)(Pe:P=∑ i∈U,d i*(1-noHitLow (l i) m t)):
    let Y:=∑ i∈U,d i*((m:ℝ)-(l i:ℝ))/(m:ℝ)
    (∑ i∈U,d i*(1-noHitLow (l i) m j))≤
      P*(iidHit (Y/P) j+(j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((m:ℝ)-(j:ℝ))):=by
  dsimp only
  let z(i:ι):ℝ:=((m:ℝ)-(l i:ℝ))/(m:ℝ)
  let f(i:ι):ℝ:=1-noHitLow (l i) m t
  let x(i:ι):ℝ:=z i/f i
  let w(i:ι):ℝ:=d i*f i/P
  let err:ℝ:=(j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((m:ℝ)-(j:ℝ))
  have mp:0<m:=by omega
  have mpR:0<(m:ℝ):=by exact_mod_cast mp
  have fz(i:ι)(hi:i∈U):0<z i ∧ z i≤f i:=by
    have z0:0<z i:=by dsimp [z];exact div_pos (sub_pos.mpr (by exact_mod_cast lm i hi)) mpR
    have z1:z i≤1:=by dsimp [z];apply (div_le_one mpR).mpr;linarith only [Nat.cast_nonneg (α:=ℝ) (l i)]
    have K:1-z i=(l i:ℝ)/(m:ℝ):=by dsimp [z];field_simp <;> ring
    have L:=noHitLow_power_le (l i) m t (lm i hi).le tm mp
    rw [←K] at L
    have H:=pow_le_pow_of_le_one (sub_nonneg.mpr z1) (sub_le_self 1 z0.le) (show 1≤t by omega)
    rw [pow_one] at H
    exact ⟨z0,by unfold f;linarith only [L,H]⟩
  have fp(i:ι)(hi:i∈U):0<f i:=(fz i hi).1.trans_le (fz i hi).2
  have w0:∀ i∈U,0≤w i:=fun i hi=>div_nonneg (mul_nonneg (d0 i hi) (fp i hi).le) Pp.le
  have w1:∑ i∈U,w i=1:=by
    simp_rw [w,←sum_div]
    change (∑ i∈U,d i*(1-noHitLow (l i) m t))/P=1
    rw [←Pe,div_self Pp.ne']
  have x1:∀ i∈U,x i≤1:=fun i hi=>(div_le_one (fp i hi)).mpr (fz i hi).2
  have X:(∑ i∈U,w i*x i)=(∑ i∈U,d i*z i)/P:=by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    dsimp [w,x];field_simp [Pp.ne',(fp i hi).ne'] <;> ring
  have R:=iidHit_jensen U w x j w0 w1 x1
  have J:(∑ i∈U,w i*((1-noHitLow (l i) m j)/f i))≤∑ i∈U,w i*(iidHit (x i) j+err):=by
    apply sum_le_sum
    intro i hi
    have L:=hypergeom_hit_ratio m (l i) t j n (lm i hi) tm jm nt np
    dsimp only at L
    apply mul_le_mul_of_nonneg_left _ (w0 i hi)
    change (1-noHitLow (l i) m j)/f i≤_
    linarith only [L]
  have E:(∑ i∈U,w i*((1-noHitLow (l i) m j)/f i))=(∑ i∈U,d i*(1-noHitLow (l i) m j))/P:=by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    dsimp [w];field_simp [Pp.ne',(fp i hi).ne'] <;> ring
  simp_rw [mul_add] at J
  rw [E,sum_add_distrib,←sum_mul,w1,one_mul] at J
  have F:=J.trans (add_le_add_right R err)
  rw [X] at F
  apply (div_le_iff₀ Pp).mp at F
  have T:(∑ i∈U,d i*((m:ℝ)-(l i:ℝ))/(m:ℝ))=∑ i∈U,d i*z i:=by apply sum_congr rfl;intro i hi;dsimp [z];ring
  rw [T]
  dsimp [err] at F
  nlinarith only [F]

#print axioms iidHit_jensen
#print axioms hypergeom_layer_jensen
end
end HeterogeneousSure
end OrderValue
