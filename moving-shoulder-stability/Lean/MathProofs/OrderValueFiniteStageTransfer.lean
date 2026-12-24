import MathProofs.OrderValueFiniteShiftError
import MathProofs.OrderValueFiniteTangentProfile
import MathProofs.OrderValueScaledStageTransfer
namespace OrderValue
open Finset Filter Set Topology
noncomputable section

def offFinite {n:ℕ}(w x:Fin n→ℝ)(t:ℝ):ℝ:=∑ i,w i*max (x i) t

theorem finite_shift_scaledClose {n:ℕ}(e:ℕ→ℝ)(K c:ℝ)(w x:ℕ→Fin n→ℝ)(v y:Fin n→ℝ)
    (ep:∀ᶠ k in atTop,0≤e k)(wp:∀ᶠ k in atTop,∀ i,0≤w k i)
    (wm:∀ᶠ k in atTop,∑ i,w k i=1)(vm:∑ i,v i=1)
    (hw:∀ i,Tendsto (fun k=>w k i) atTop (𝓝 (v i)))
    (hx:∀ i,Tendsto (fun k=>x k i) atTop (𝓝 (y i))):
    ScaledClose e K (fun k t=>shiftedFinite (w k) (x k) c (e k) t)
      (fun k t=>shiftedFinite v y c (e k) t):=by
  intro δ hp
  have H:=finite_shift_coeff_tends w x v y hw hx
  filter_upwards [ep,wp,wm,H.eventually_lt_const hp] with k ek pk mk hk
  intro t _
  exact (finite_shift_error (w k) v (x k) y c (e k) t ek pk mk vm).trans
    (mul_le_mul_of_nonneg_left hk.le ek)

theorem finite_off_uniformClose {n:ℕ}(K:ℝ)(w x:ℕ→Fin n→ℝ)(v y:Fin n→ℝ)
    (wp:∀ᶠ k in atTop,∀ i,0≤w k i)(hy:∀ i,|y i|≤K)
    (hw:∀ i,Tendsto (fun k=>w k i) atTop (𝓝 (v i)))
    (hx:∀ i,Tendsto (fun k=>x k i) atTop (𝓝 (y i))):
    UniformClose K (fun k=>offFinite (w k) (x k)) (fun _=>offFinite v y):=by
  have F:Tendsto (fun k=>∑ i,w k i*|x k i-y i|) atTop (𝓝 (∑ i:Fin n,v i*|y i-y i|)):=by
    exact tendsto_finset_sum _ (fun i _=>(hw i).mul (((hx i).sub tendsto_const_nhds).abs))
  have G:Tendsto (fun k=>∑ i,|w k i-v i|) atTop (𝓝 (∑ i:Fin n,|v i-v i|)):=by
    exact tendsto_finset_sum _ (fun i _=>((hw i).sub tendsto_const_nhds).abs)
  have H:Tendsto (fun k=>(∑ i,w k i*|x k i-y i|)+K*(∑ i,|w k i-v i|)) atTop (𝓝 0):=by
    simpa only [sub_self,abs_zero,mul_zero,zero_mul,sum_const_zero,add_zero] using F.add (G.const_mul K)
  intro δ hp
  filter_upwards [wp,H.eventually_lt_const hp] with k pk hk t ht
  have ta:|t|≤K:=by rw [abs_of_nonneg ht.1];exact ht.2
  exact (finite_off_error (w k) v (x k) y t K pk ta hy).trans hk.le

theorem fixed_shift_bounded {n:ℕ}(e:ℕ→ℝ)(K c:ℝ)(v y:Fin n→ℝ)(ep:∀ᶠ k in atTop,0≤e k ∧ e k≤1)
    (vp:∀ i,0≤v i)(vm:∑ i,v i=1)(Kp:0≤K):
    StageBounded K (|c|+K+∑ i,v i*|y i|) (fun k t=>shiftedFinite v y c (e k) t):=by
  filter_upwards [ep] with k ek
  intro t ht
  unfold shiftedFinite
  calc
    |∑ i,v i*max (c+e k*y i) t|≤∑ i,|v i*max (c+e k*y i) t|:=abs_sum_le_sum_abs _ _
    _≤∑ i,v i*(|c|+K+|y i|):=by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (vp i)]
      apply mul_le_mul_of_nonneg_left _ (vp i)
      have A:|c+e k*y i|≤|c|+|y i|:=by
        have h:=abs_add_le c (e k*y i)
        rw [abs_mul,abs_of_nonneg ek.1] at h
        nlinarith only [h,mul_le_mul_of_nonneg_right ek.2 (abs_nonneg (y i))]
      have T:|t|≤K:=by rw [abs_of_nonneg ht.1];exact ht.2
      exact abs_max_le_max_abs_abs.trans (max_le (by linarith only [A,Kp]) (by linarith only [T,abs_nonneg c,abs_nonneg (y i)]))
    _=_:=by simp only [mul_add,sum_add_distrib,←sum_mul,vm,one_mul]

theorem finite_spread_correspondence {n:ℕ}(w x:Fin n→ℝ)(wm:∑ i,w i=1)(wp:∀ i,0≤w i)
    (c e t:ℝ)(ep:0<e):
    spreadStage c (signedProfile w x) e t=shiftedFinite w x c e t:=by
  unfold spreadStage
  rw [if_neg (ne_of_gt ep)]
  unfold signedProfile shiftedFinite
  rw [mul_sum]
  have E:∑ i,w i*c=c:=by rw [←sum_mul,wm,one_mul]
  calc
    c+(∑ i,e*(w i*max (x i) ((t-c)/e)))=
      (∑ i,w i*c)+(∑ i,e*(w i*max (x i) ((t-c)/e))):=by rw [E]
    _=∑ i,w i*max (c+e*x i) t:=by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have M:max (c+e*x i) t=c+e*max (x i) ((t-c)/e):=by
        rw [mul_max_of_nonneg _ _ ep.le,add_max]
        have Q:c+e*((t-c)/e)=t:=by field_simp <;> ring
        rw [Q]
      rw [M]
      ring

theorem off_excess_correspondence {n:ℕ}(w x:Fin n→ℝ)(z t:ℝ):
    (∑ i,w i)*t+finiteExcess w x z t=z+offFinite w x t:=by
  unfold finiteExcess offFinite
  rw [sum_mul]
  have E:(∑ i,w i*t)+ (z+∑ i,w i*max (x i-t) 0)=z+∑ i,w i*(t+max (x i-t) 0):=by
    simp only [mul_add,sum_add_distrib]
    ring
  rw [E]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1
  rw [add_max]
  simp
  all_goals rw [show t+(x i-t)=x i by ring,max_comm]

#print axioms finite_shift_scaledClose
#print axioms finite_off_uniformClose
#print axioms fixed_shift_bounded
#print axioms finite_spread_correspondence
#print axioms off_excess_correspondence
end
end OrderValue
