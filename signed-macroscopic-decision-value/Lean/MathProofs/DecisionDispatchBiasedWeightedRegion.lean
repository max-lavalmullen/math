import MathProofs.DecisionDispatchBiasedWeightedApproximation
import MathProofs.DecisionDispatchBiasedWeightedMass
import MathProofs.DecisionDispatchBiasedBalanceRepair
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
/-- Uniform finite-region approximation: one common weighted signed law
works simultaneously for all normalized localized payoffs. -/
theorem biased_weighted_region_eventual (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (odd:Bool)
    (c ε:ℝ) (hc:0<c) (he:0<ε):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω → ℝ) (F:Ω → Fin n → Bool)
      (mn:∀ ω,0 ≤ μ ω) (ms:∑ ω,μ ω=1)
      (M:biasedMarginal p μ F (2*(s+1)+(if odd then 1 else 0))),
      ∃ w t:Ω⊕Bool → ℝ,
        (∀ i,0 ≤ w i)∧(∀ i,-p ≤ t i)∧(∀ i,t i ≤ 1-p)∧
        (∑ i,w i ≤ ((s+1).factorial:ℝ)*(p*(1-p))^(s+1))∧
        (odd=true  →  (∑ i,w i*t i)=0)∧
        (∀ (g:ℝ → ℝ), (∀ x, |x|<c  →  g x=0)  → 
          (∀ x,-p ≤ x  →  x ≤ 1-p  →  |g x| ≤ 1)  → 
          |(n:ℝ)^(s+1)*(∑ ω,μ ω*(centeredFraction p (F ω))^(2*(s+1))*g (centeredFraction p (F ω))) -
            ∑ i,w i*g (t i)| ≤ ε):=by
  let B:ℝ:=((s+1).factorial:ℝ)*(p*(1-p))^(s+1)
  let η(n:ℕ):ℝ:=biasedMacroEta c (n:ℝ)
  let e(n:ℕ):ℝ:=biasedErr (s+1)*η n
  let δ(n:ℕ):ℝ:=e n*(2+e n)/(1-e n)^2
  let L:ℝ:=2*(|(1-2*p)*(s+1:ℕ)| *B)*(1/p+1/(1-p))
  have BP:0<B:=mul_pos (by positivity) (pow_pos (mul_pos hp (sub_pos.mpr hp1)) _)
  have A:=biased_macro_eta_zero c
  have E:=A.const_mul (biasedErr (s+1))
  rw [mul_zero] at E
  have U:=A.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  have V:=E.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  have D:Tendsto (fun n=>δ n) atTop (𝓝 0):=by
    have N:=E.mul ((tendsto_const_nhds (x:=(2:ℝ))).add E)
    have K:=((tendsto_const_nhds (x:=(1:ℝ))).sub E).pow 2
    simpa [δ,e] using N.div K (by norm_num)
  have X:= (D.mul_const B).eventually_lt (tendsto_const_nhds (x:=ε/2)) (by simp;linarith)
  have Y:= (nat_real_inv_zero.const_mul L).eventually_lt (tendsto_const_nhds (x:=ε/2)) (by simp;linarith)
  filter_upwards [eventually_ge_atTop (s+1),eventually_gt_atTop (0:ℕ),U,V,X,Y] with n hn h0 u v x y
  intro Ω _ μ F mn ms M
  let z:Ω → ℝ:=biasedSpectralWeight p (s+1) μ F
  let q(ω:Ω):ℝ:=centeredFraction p (F ω)
  have k:2*(s+1) ≤ 2*(s+1)+(if odd then 1 else 0):=by omega
  have MM:=biased_marginal_implies_moments p μ F _ M
  obtain ⟨zn,zb⟩:=biased_spectral_weight_mass p (s+1) _ n hp.le hp1.le h0 μ F mn ms MM k
  have N:0<(n:ℝ):=by exact_mod_cast h0
  have ql:∀ ω,-p ≤ q ω:=fun ω=>(centered_fraction_bounds p (F ω) (by simpa using h0)).1
  have qu:∀ ω,q ω ≤ 1-p:=fun ω=>(centered_fraction_bounds p (F ω) (by simpa using h0)).2
  have en:0 ≤ η n:=by unfold η biasedMacroEta;positivity
  have ee:0 ≤ e n:=mul_nonneg (biased_err_nonneg _) en
  have E1:∀ ω,c ≤ |q ω|  →  |(1-2*p)/centeredSum p (F ω)| ≤ η n:=by
    intro ω h;simpa [η] using (macro_bias_eta_both p c hp.le hp1.le hc (by simpa using h0) (F ω) h).1
  have E2:∀ ω,c ≤ |q ω|  →  p*(1-p)*(n:ℝ)/(centeredSum p (F ω))^2 ≤ η n:=by
    intro ω h;simpa [η] using (macro_bias_eta_both p c hp.le hp1.le hc (by simpa using h0) (F ω) h).2
  have approx (g:ℝ → ℝ) (gz:∀ x,|x|<c  →  g x=0) (gb:∀ x,-p ≤ x  →  x ≤ 1-p  →  |g x| ≤ 1):
      |(n:ℝ)^(s+1)*(∑ ω,μ ω*(q ω)^(2*(s+1))*g (q ω)) - ∑ ω,z ω*g (q ω)| ≤ δ n*B:=by
    have H:=biased_weighted_payoff_approximation p μ F _ (s+1) ms MM mn k
      (by simpa using hn) (by simpa using h0) hp.le hp1.le c (η n) 1 hc en u.le ee v
      zero_le_one g gz gb E1 (by simpa using E2)
    simpa [q,z,biasedSpectralWeight,e,δ,B,mul_assoc] using H
  cases ho:odd with
  | false=>
    let w:Ω⊕Bool → ℝ:=Sum.elim z (fun _=>0)
    let t:Ω⊕Bool → ℝ:=Sum.elim q (fun _=>0)
    refine ⟨w,t,?_,?_,?_,?_,by simp,?_⟩
    · intro i;cases i with
      | inl i=>exact zn i
      | inr i=>exact le_rfl
    · intro i;cases i <;> simp [t,ql,hp.le]
    · intro i;cases i <;> simp [t,qu,hp1.le]
    · rw [Fintype.sum_sum_type];simpa [w] using zb
    · intro g gz gb
      rw [Fintype.sum_sum_type]
      simp only [w,t,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
      exact (approx g gz gb).trans (by linarith)
  | true=>
    obtain ⟨w,t,wn,tl,tu,wb,zero,repair⟩:=biased_weighted_balance_repair p B hp hp1 BP z q zn ql qu zb
    have tilt:∑ ω,z ω*q ω=((1-2*p)*(s+1:ℕ)/(n:ℝ))*(∑ ω,z ω):=
      biased_spectral_weight_tilt p s _ n h0 (by omega) μ F ms MM (by simp [ho])
    have sumN:0 ≤ ∑ ω,z ω:=sum_nonneg fun ω _=>zn ω
    have R: |∑ ω,z ω*q ω| ≤ |(1-2*p)*(s+1:ℕ)| *B/(n:ℝ):=by
      rw [tilt,abs_mul,abs_div,abs_of_nonneg N.le,abs_of_nonneg sumN]
      calc
        _ ≤ (|(1-2*p)*(s+1:ℕ)|/(n:ℝ))*B:=mul_le_mul_of_nonneg_left zb (by positivity)
        _=_:=by ring
    have Q:2*(|∑ ω,z ω*q ω|/p+|∑ ω,z ω*q ω|/(1-p)) ≤ L*(1/(n:ℝ)):=by
      have R1:=div_le_div_of_nonneg_right R hp.le
      have R2:=div_le_div_of_nonneg_right R (sub_nonneg.mpr hp1.le)
      unfold L
      calc
        _ ≤ 2*((|(1-2*p)*(s+1:ℕ)| *B/(n:ℝ))/p+(|(1-2*p)*(s+1:ℕ)| *B/(n:ℝ))/(1-p)):=by linarith
        _=_:=by ring
    refine ⟨w,t,wn,tl,tu,wb,fun _=>zero,?_⟩
    intro g gz gb
    have W:=repair g 1 gb
    have Z:=approx g gz gb
    change |(n:ℝ)^(s+1)*(∑ ω,μ ω*(q ω)^(2*(s+1))*g (q ω)) - ∑ i,w i*g (t i)| ≤ ε
    calc
      _ ≤ |(n:ℝ)^(s+1)*(∑ ω,μ ω*(q ω)^(2*(s+1))*g (q ω)) - ∑ ω,z ω*g (q ω)|+
         |(∑ ω,z ω*g (q ω))-(∑ i,w i*g (t i))|:=by
        convert abs_add_le ((n:ℝ)^(s+1)*(∑ ω,μ ω*(q ω)^(2*(s+1))*g (q ω)) - ∑ ω,z ω*g (q ω))
          ((∑ ω,z ω*g (q ω))-(∑ i,w i*g (t i))) using 1 <;> ring
      _ ≤ δ n*B+L*(1/(n:ℝ)):=add_le_add Z (by simpa using W.trans (by simpa using Q))
      _ ≤ ε:=by linarith
#print axioms biased_weighted_region_eventual
end
end DecisionDispatch
