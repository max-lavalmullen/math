import MathProofs.DecisionDispatchPersuasionParityUpper
import MathProofs.DecisionDispatchPersuasionLimit
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {J:Type} [Fintype J]
theorem persuasion_parity_outward_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ)
    (odd:Bool) (d:ℝ) (d0:odd=false → d=0) (lo:-1/(1-p)≤d) (hi:d≤1/p) (A D b y:J→ℝ)
    (bn:∀ j,0≤b j)
    (dom:∀ j x,-p≤x → x≤1-p → A j*x+D j≤x^(2*(s+1))*(1+d*x))
    (Ω:ℕ→Type) [∀ n,Fintype (Ω n)]
    (μ:∀ n,Ω n→ℝ) (F:∀ n,Ω n→Fin n→Bool) (w:∀ n,J→Ω n→ℝ) (q:ℕ→J→ℝ)
    (valid:∀ᶠ n:ℕ in atTop,
      (∀ i,0≤μ n i) ∧ (∑ i,μ n i=1) ∧
      biasedMarginal p (μ n) (F n) (2*(s+1)+(if odd then 1 else 0)) ∧
      (∀ j i,0≤w n j i) ∧ (∀ i,∑ j,w n j i≤μ n i) ∧
      (∀ j,q n j*(∑ i,w n j i)=∑ i,w n j i*centeredFraction p (F n i)))
    (bm:∀ j,Tendsto (fun n:ℕ=>(n:ℝ)^(s+1)*(∑ i,w n j i)) atTop (𝓝 (b j)))
    (mono:∀ᶠ n:ℕ in atTop,∀ j,A j*y j+D j≤A j*q n j+D j):
    (∑ j,b j*(A j*y j+D j))≤((s+1).factorial:ℝ)*(p*(1-p))^(s+1):=by
  have D0:∀ j,D j≤0:=by
    intro j
    have H:=dom j 0 (by linarith) (by linarith)
    rw [zero_pow (by omega),zero_mul,mul_zero,zero_add] at H
    exact H
  apply persuasion_limit_price b y A D (fun (n:ℕ) j=>(n:ℝ)^(s+1)*(∑ i,w n j i)) (fun _=>y) _ (1+|d|) bn
    (by positivity) bm (fun _=>tendsto_const_nhds)
  intro δ ε δp ep
  obtain ⟨c,cp,small⟩:=persuasion_affine_small A D D0 δ δp
  filter_upwards [valid,mono,persuasion_joint_parity_eventual_upper p hp hp1 s odd d c δ ε d0 cp ep lo hi A D dom small δp.le] with n V Mono U
  obtain ⟨mn,ms,M,wn,row,mean⟩:=V
  have H:=U (Ω n) (μ n) (F n) mn ms M (w n) (q n) wn row mean
  rw [mul_sum] at H
  refine (sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (sub_le_sub_right (Mono j) δ)
      (mul_nonneg (by positivity) (sum_nonneg fun i _=>wn j i))).trans ?_
  simpa [mul_assoc] using H
#print axioms persuasion_parity_outward_upper
end
end DecisionDispatch
