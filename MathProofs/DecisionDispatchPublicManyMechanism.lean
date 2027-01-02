import MathProofs.DecisionDispatchPublicManyOutsideBridge
import MathProofs.DecisionDispatchPublicManyEvenWelfare
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P J:Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1000000
theorem public_many_outward_with_remainder (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (mass y:(P→Bool)→J→ℝ) (bn:∀ z j,0 ≤ mass z j)
    (yl:∀ z j,-p<y z j) (yu:∀ z j,y z j<1-p) (yn:∀ z j,y z j≠0)
    (x:(P→Bool)→ℝ×ℝ) (hx:∀ z,x z∈persuasionJoint p (1-p) (2*s) (mass z) (y z))
    (cap:publicManyRegionClosed p ((s.factorial:ℝ)*(p*(1-p))^s) odd x)
    (a:(P→Bool)→ℝ) (ap:∀ z,0<a z) (ε:ℝ) (ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∃ (Ω:Type) (_:Fintype Ω) (μ:(P→Bool)→Ω→ℝ) (F:(P→Bool)→Ω→Fin n→Bool)
        (w:(P→Bool)→J→Ω→ℝ),
        (∀ b v,0≤μ b v)∧(∀ b,∑ v,μ b v=1)∧
        biasedMarginal p (publicManyMass p μ) (publicManyFact F) (publicBitOrder s odd)∧
        (∀ b v,(∀ j,0≤w b j v)∧(∑ j,w b j v)≤μ b v)∧
        (∀ b j,|(n:ℝ)^s*(∑ v,w b j v)-mass b j|<ε)∧
        (∀ b j,0 < mass b j→0 < y b j*((∑ v,w b j v*centeredFraction p (F b v))/(∑ v,w b j v)-y b j))∧
        (∀ b,let r:=fun i=>μ b i-∑ j,w b j i
          (0<∑ i,r i)∧|(∑ i,r i*centeredFraction p (F b i))/(∑ i,r i)|<a b):=by
  have A:=public_many_outward_boundary p hp hp1 s hs odd mass y bn yl yu yn x hx cap ε ep
  have Pow:Tendsto (fun n:ℕ=>(n:ℝ)^s) atTop atTop:=(tendsto_pow_atTop hs.ne').comp tendsto_natCast_atTop_atTop
  have Large:∀ᶠ n:ℕ in atTop,∀ b,2*(∑ j,(mass b j+ε))≤(n:ℝ)^s:=by
    apply Filter.eventually_all.mpr;intro b
    exact Pow.eventually (eventually_ge_atTop _)
  have Size:∀ᶠ n:ℕ in atTop,∀ b,p*(1-p)/(n:ℝ)<publicManyProb p b*(a b)^2/2:=by
    apply Filter.eventually_all.mpr;intro b
    have B:0<publicManyProb p b*(a b)^2/2:=div_pos (mul_pos (public_many_prob_pos p hp hp1 b) (sq_pos_of_pos (ap b))) (by norm_num)
    have L:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have V:Tendsto (fun n:ℕ=>p*(1-p)/(n:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using L.const_mul (p*(1-p))
    exact V.eventually_lt (tendsto_const_nhds (x:=publicManyProb p b*(a b)^2/2)) B
  filter_upwards [A,Large,Size,eventually_gt_atTop (0:ℕ)] with n H L S N
  obtain ⟨Ω,inst,μ,F,w,mn,ms,M,row,Mass,O⟩:=H
  letI:Fintype Ω:=inst
  have W:∀ b,(∑ j,∑ i,w b j i)≤1/2:=by
    intro b
    have T:(n:ℝ)^s*(∑ j,∑ i,w b j i)≤∑ j,(mass b j+ε):=by
      rw [mul_sum]
      exact sum_le_sum (f:=fun j:J=>(n:ℝ)^s*(∑ i:Ω,w b j i)) (g:=fun j:J=>mass b j+ε) (fun j _=>by linarith [(abs_lt.mp (Mass b j)).2])
    have np:0<(n:ℝ)^s:=by positivity
    have C:(∑ j,∑ i,w b j i)≤(∑ j,(mass b j+ε))/(n:ℝ)^s:=(le_div_iff₀ np).mpr (by linarith)
    have D:(∑ j,(mass b j+ε))/(n:ℝ)^s≤1/2:=(div_le_iff₀ np).mpr (by linarith [L b])
    exact C.trans D
  have hk:2≤publicBitOrder s odd:=by unfold publicBitOrder;cases odd <;> simp <;> omega
  exact ⟨Ω,inst,μ,F,w,mn,ms,M,row,Mass,O,public_many_remainder_obedient p hp hp1 n _ N hk μ F mn ms M w
    (fun b j i=>(row b i).1 j) (fun b i=>(row b i).2) a ap W S⟩
theorem public_many_three_action_strict (a t:ℝ) (ap:0<a) (sgn:Bool)
  (H:0<(if sgn then a else -a)*(t-(if sgn then a else -a))):
  if sgn then 0<t-a∧-t-a<t-a else 0< -t-a∧t-a< -t-a:=by
  cases sgn
  · simp only [Bool.false_eq_true,if_false] at H ⊢
    have hn:t-(-a)<0:=(mul_pos_iff.mp H).resolve_left (fun h=>by linarith [h.1]) |>.2
    constructor <;> linarith
  · simp only [if_true] at H ⊢
    have hp:0<t-a:=pos_of_mul_pos_right H ap.le
    constructor <;> linarith
theorem public_many_zero_action_strict (a t:ℝ) (H:|t|<a):t-a<0∧-t-a<0:=by
  obtain ⟨l,u⟩:=abs_lt.mp H
  constructor <;> linarith
#print axioms public_many_outward_with_remainder
#print axioms public_many_three_action_strict
#print axioms public_many_zero_action_strict
end
end DecisionDispatch
