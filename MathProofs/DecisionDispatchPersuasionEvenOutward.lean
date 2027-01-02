import MathProofs.DecisionDispatchPersuasionEvenRegion
import MathProofs.DecisionDispatchPersuasionParityOutwardUpper
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J]
theorem persuasion_even_outward_necessary (p:ℝ) (hp:0 < p) (hp1:p<1) (s:ℕ)
    (b y:J→ℝ) (bn:∀ j,0≤b j)
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,Ω n→ℝ) (F:∀ n,Ω n→Fin n→Bool) (w:∀ n,J→Ω n→ℝ) (q:ℕ→J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ i,0≤μ n i) ∧ (∑ i,μ n i=1) ∧
      biasedMarginal p (μ n) (F n) (2*(s+1)) ∧
      (∀ j i,0≤w n j i) ∧ (∀ i,∑ j,w n j i≤μ n i) ∧
      (∀ j,q n j*(∑ i,w n j i)=∑ i,w n j i*centeredFraction p (F n i)))
    (bm:∀ j,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n j i)) atTop (𝓝 (b j)))
    (out:∀ᶠ n:ℕ in atTop,∀ j,y j*(q n j-y j)≥0):
    (∑ j,b j*(y j)^(2*(s+1)))≤((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
  let A(j:J):ℝ:=((2*(s+1):ℕ):ℝ)*(y j)^(2*(s+1)-1)
  let D(j:J):ℝ:=(y j)^(2*(s+1))-A j*y j
  have dom:∀ j t,-p≤t → t≤1-p → A j*t+D j≤t^(2*(s+1))*(1+0*t):=by
    intro j t _ _
    have H:=persuasion_even_tangent (s+1) t (y j)
    unfold A D
    simpa only [zero_mul,add_zero,mul_one] using (show (((2*(s+1):ℕ):ℝ)*(y j)^(2*(s+1)-1))*t+
      ((y j)^(2*(s+1))-((2*(s+1):ℕ):ℝ)*(y j)^(2*(s+1)-1)*y j)≤_ by linarith)
  have mono:∀ᶠ n:ℕ in atTop,∀ j,A j*y j+D j≤A j*q n j+D j:=by
    filter_upwards [out] with n N
    intro j
    have E:y j^(2*(s+1)-1)=y j^(2*s)*y j:=by rw [show 2*(s+1)-1=2*s+1 by omega,pow_succ]
    have W:0≤y j^(2*s):=(show Even (2*s) from ⟨s,by omega⟩).pow_nonneg _
    have H:0≤A j*(q n j-y j):=by
      unfold A;rw [E,mul_assoc,mul_assoc]
      exact mul_nonneg (by positivity) (mul_nonneg W (N j))
    linarith
  have H:=persuasion_parity_outward_upper p hp hp1 s false 0 (fun _=>rfl)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hp1.le)) (by positivity) A D b y bn dom Ω μ F w q
    (by simpa using valid) bm mono
  simpa [A,D] using H

#print axioms persuasion_even_outward_necessary
end
end DecisionDispatch
