import MathProofs.OrderValueUniformActual
namespace OrderValue
open Finset Filter Set Topology
noncomputable section

def shiftedFinite {n:ℕ}(w x:Fin n→ℝ)(c e t:ℝ):ℝ:=∑ i,w i*max (c+e*x i) t

/-- Uniform in the continuation strike: changes of internal mass cancel
against the common unshifted atom, so the error carries a factor e. -/
theorem finite_shift_error {n:ℕ}(w v x y:Fin n→ℝ)(c e t:ℝ)
    (ep:0≤e)(wp:∀ i,0≤w i)(wm:∑ i,w i=1)(vm:∑ i,v i=1):
    |shiftedFinite w x c e t-shiftedFinite v y c e t|≤
    e*((∑ i,w i*|x i-y i|)+(∑ i,|w i-v i| * |y i|)):=by
  let a:=max c t
  have E:shiftedFinite w x c e t-shiftedFinite v y c e t=
    (∑ i,w i*(max (c+e*x i) t-max (c+e*y i) t))+
    (∑ i,(w i-v i)*(max (c+e*y i) t-a)):=by
      unfold shiftedFinite
      have W:(∑ i,w i*a)=a:=by rw [←sum_mul,wm,one_mul]
      have V:(∑ i,v i*a)=a:=by rw [←sum_mul,vm,one_mul]
      simp only [mul_sub,sub_mul,sum_sub_distrib,W,V]
      ring
  rw [E]
  have F:|(∑ i,w i*(max (c+e*x i) t-max (c+e*y i) t))|≤e*(∑ i,w i*|x i-y i|):=by
    calc
      _≤∑ i,|w i*(max (c+e*x i) t-max (c+e*y i) t)|:=abs_sum_le_sum_abs _ _
      _≤∑ i,e*(w i*|x i-y i|):=by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (wp i)]
        have H:=abs_max_sub_max_le_abs (c+e*x i) (c+e*y i) t
        rw [show (c+e*x i)-(c+e*y i)=e*(x i-y i) by ring,abs_mul,abs_of_nonneg ep] at H
        nlinarith only [mul_le_mul_of_nonneg_left H (wp i)]
      _=_:=by rw [mul_sum]
  have G:|(∑ i,(w i-v i)*(max (c+e*y i) t-a))|≤e*(∑ i,|w i-v i| * |y i|):=by
    calc
      _≤∑ i,|(w i-v i)*(max (c+e*y i) t-a)|:=abs_sum_le_sum_abs _ _
      _≤∑ i,e*(|w i-v i| * |y i|):=by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have H:=abs_max_sub_max_le_abs (c+e*y i) c t
        rw [show c+e*y i-c=e*y i by ring,abs_mul,abs_of_nonneg ep] at H
        dsimp [a]
        nlinarith only [mul_le_mul_of_nonneg_left H (abs_nonneg (w i-v i))]
      _=_:=by rw [mul_sum]
  linarith only [abs_add_le (∑ i,w i*(max (c+e*x i) t-max (c+e*y i) t))
      (∑ i,(w i-v i)*(max (c+e*y i) t-a)),F,G]

/-- Fixed width uniform continuity for the unnormalised contamination stage. -/
theorem finite_off_error {n:ℕ}(w v x y:Fin n→ℝ)(t K:ℝ)
    (wp:∀ i,0≤w i)(ht:|t|≤K)(hy:∀ i,|y i|≤K):
    |(∑ i,w i*max (x i) t)-(∑ i,v i*max (y i) t)|≤
       (∑ i,w i*|x i-y i|)+K*(∑ i,|w i-v i|):=by
  have E:(∑ i,w i*max (x i) t)-(∑ i,v i*max (y i) t)=
    (∑ i,w i*(max (x i) t-max (y i) t))+
    (∑ i,(w i-v i)*max (y i) t):=by
      simp only [mul_sub,sub_mul,sum_sub_distrib]
      ring
  rw [E]
  have F:|(∑ i,w i*(max (x i) t-max (y i) t))|≤∑ i,w i*|x i-y i|:=by
    calc
      _≤∑ i,|w i*(max (x i) t-max (y i) t)|:=abs_sum_le_sum_abs _ _
      _≤_:=by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (wp i)]
        exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) (wp i)
  have G:|(∑ i,(w i-v i)*max (y i) t)|≤K*(∑ i,|w i-v i|):=by
    calc
      _≤∑ i,|(w i-v i)*max (y i) t|:=abs_sum_le_sum_abs _ _
      _≤∑ i,K*|w i-v i|:=by
        apply sum_le_sum
        intro i _
        rw [abs_mul,mul_comm K]
        have H:|max (y i) t|≤K:=(abs_max_le_max_abs_abs).trans (max_le (hy i) ht)
        exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
      _=_:=by rw [mul_sum]
  linarith only [abs_add_le (∑ i,w i*(max (x i) t-max (y i) t)) (∑ i,(w i-v i)*max (y i) t),F,G]

/-- Finite coordinate convergence implies the normalized shift error goes to zero. -/
theorem finite_shift_coeff_tends {n:ℕ}(w x:ℕ→Fin n→ℝ)(v y:Fin n→ℝ)
    (hw:∀ i,Tendsto (fun k=>w k i) atTop (𝓝 (v i)))
    (hx:∀ i,Tendsto (fun k=>x k i) atTop (𝓝 (y i))):
    Tendsto (fun k=>(∑ i,w k i*|x k i-y i|)+(∑ i,|w k i-v i| * |y i|)) atTop (𝓝 0):=by
  have F:Tendsto (fun k=>∑ i,w k i*|x k i-y i|) atTop (𝓝 (∑ i:Fin n,v i*|(y i)-(y i)|)):=by
    exact tendsto_finset_sum _ (fun i _=>(hw i).mul (((hx i).sub tendsto_const_nhds).abs))
  have G:Tendsto (fun k=>∑ i,|w k i-v i| * |y i|) atTop (𝓝 (∑ i:Fin n,|v i-v i| * |y i|)):=by
    exact tendsto_finset_sum _ (fun i _=>((hw i).sub tendsto_const_nhds).abs.mul tendsto_const_nhds)
  simpa only [sub_self,abs_zero,mul_zero,zero_mul,sum_const_zero,add_zero] using F.add G

#print axioms finite_shift_error
#print axioms finite_off_error
#print axioms finite_shift_coeff_tends
end
end OrderValue
