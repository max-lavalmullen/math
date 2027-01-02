import MathProofs.DecisionDispatchBiasedEvenUpper
import MathProofs.DecisionDispatchBiasedGrid
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
theorem biased_macro_eta_zero (c:ℝ):Tendsto (fun n:ℕ=>biasedMacroEta c (n:ℝ)) atTop (𝓝 0):=by
  have A:=nat_real_inv_zero.const_mul (1/c)
  have B:=nat_real_inv_zero.const_mul (1/c^2)
  have H:=A.add B
  simp only [mul_zero,add_zero] at H
  apply H.congr
  intro n
  unfold biasedMacroEta
  ring
theorem biased_scaled_choose_bound (n s:ℕ) (hn:0<n) (v K L R:ℝ)
    (hv:0≤v) (hK:0<K) (h:K*(n:ℝ)^(2*s)*L≤(s.factorial:ℝ)^2*(Nat.choose n s:ℝ)*v^s*R):
    (n:ℝ)^s*L≤(s.factorial:ℝ)*v^s*max 0 R/K:=by
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have F:0<(s.factorial:ℝ):=by positivity
  have P:0<(n:ℝ)^s:=pow_pos N _
  have E:(Nat.choose n s:ℝ)≤(n:ℝ)^s/(s.factorial:ℝ):=Nat.choose_le_pow_div (α:=ℝ) s n
  have H:K*(n:ℝ)^(2*s)*L≤(s.factorial:ℝ)*(n:ℝ)^s*v^s*max 0 R:=by
    refine h.trans ?_
    calc
      _≤(s.factorial:ℝ)^2*(Nat.choose n s:ℝ)*v^s*max 0 R:=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _=(Nat.choose n s:ℝ)*((s.factorial:ℝ)^2*v^s*max 0 R):=by ring
      _≤((n:ℝ)^s/(s.factorial:ℝ))*((s.factorial:ℝ)^2*v^s*max 0 R):=
        mul_le_mul_of_nonneg_right E (by positivity)
      _=_:=by field_simp [F.ne'];ring
  rw [show 2*s=s+s by omega,pow_add] at H
  have Q: (n:ℝ)^s*(K*((n:ℝ)^s*L))≤(n:ℝ)^s*((s.factorial:ℝ)*v^s*max 0 R):=by
    convert H using 1 <;> ring
  apply (le_div_iff₀ hK).mpr
  rw [mul_comm]
  exact (le_of_mul_le_mul_left Q P)
/-- Uniform asymptotic upper bound for arbitrary hidden-label finite laws,
for either even or odd independence. For even order the slope must vanish;
odd order permits an affine nonnegative majorant on the signed support. -/
theorem biased_affine_eventual_upper (p:ℝ) (hp:0<p) (hp1:p<1) (s k:ℕ)
    (odd:Bool) (hk:2*(s+1)+(if odd then 1 else 0)≤k)
    (f:ℝ→ℝ) (c C D ε:ℝ) (hc:0<c) (he:0<ε)
    (flat:odd=false→D=0)
    (H:∀ t,-p≤t→t≤1-p→0≤C+D*t)
    (zero:∀ t,|t|<c→f t=0)
    (major:∀ t,-p≤t→t≤1-p→c≤|t|→f t≤(C+D*t)*t^(2*(s+1))):
    ∀ᶠ n:ℕ in atTop,∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (mn:∀ ω,0≤μ ω) (ms:∑ ω,μ ω=1) (M:biasedMarginal p μ F k),
      (n:ℝ)^(s+1)*(∑ ω,μ ω*f (centeredFraction p (F ω)))≤
        (C*(s+1).factorial*(p*(1-p))^(s+1):ℝ)+ε:=by
  let η(n:ℕ):ℝ:=biasedMacroEta c (n:ℝ)
  let e(n:ℕ):ℝ:=biasedErr (s+1)*η n
  let R(n:ℕ):ℝ:=C+D*((1-2*p)*(s+1:ℕ)/(n:ℝ))
  let B:ℝ:=((s+1).factorial:ℝ)*(p*(1-p))^(s+1)
  have Cp:0≤C:=by simpa using H 0 (by linarith) (by linarith)
  have E:=biased_macro_eta_zero c
  have T:=E.const_mul (biasedErr (s+1))
  rw [mul_zero] at T
  have U:=E.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  have V:=T.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  have RT:Tendsto R atTop (𝓝 C):=by
    have Q:=nat_real_inv_zero.const_mul (D*((1-2*p)*(s+1:ℕ)))
    have W:=(tendsto_const_nhds (x:=C)).add Q
    simp only [mul_zero,add_zero] at W
    apply W.congr
    intro n
    unfold R;ring
  have Rmax:=tendsto_const_nhds (x:=(0:ℝ)) |>.max RT
  rw [max_eq_right Cp] at Rmax
  have K: Tendsto (fun n=> (1-e n)^2) atTop (𝓝 1):=by
    have W:=((tendsto_const_nhds (x:=(1:ℝ))).sub T).pow 2
    simpa [e] using W
  have L: Tendsto (fun n=>B*max 0 (R n)/(1-e n)^2) atTop (𝓝 (B*C)):=by
    have W:= (Rmax.const_mul B).div K one_ne_zero
    simpa using W
  have Z:=L.eventually_lt (tendsto_const_nhds (x:=B*C+ε)) (by linarith)
  filter_upwards [eventually_ge_atTop (s+1),eventually_gt_atTop (0:ℕ),U,V,Z] with n hn h0 u v z
  intro Ω _ μ F mn ms M
  have hp0:0<(n:ℝ):=by exact_mod_cast h0
  have en:0≤η n:=by unfold η biasedMacroEta;positivity
  have ee:0<1-e n:=by linarith
  have E1:∀ ω,c≤|centeredFraction p (F ω)|→|(1-2*p)/centeredSum p (F ω)|≤η n:=by
    intro ω h;simpa [η] using (macro_bias_eta_both p c hp.le hp1.le hc (by simpa using h0) (F ω) h).1
  have E2:∀ ω,c≤|centeredFraction p (F ω)|→p*(1-p)*(n:ℝ)/(centeredSum p (F ω))^2≤η n:=by
    intro ω h;simpa [η] using (macro_bias_eta_both p c hp.le hp1.le hc (by simpa using h0) (F ω) h).2
  have Hfin:(1-e n)^2*(n:ℝ)^(2*(s+1))*(∑ ω,μ ω*f (centeredFraction p (F ω)))≤
      ((s+1).factorial:ℝ)^2*(Nat.choose n (s+1):ℝ)*(p*(1-p))^(s+1)*R n:=by
    cases ho:odd with
    | false=>
      have d:=flat ho
      have A:=biased_even_operational_upper p μ F k (s+1) ms (biased_marginal_implies_moments p μ F k M) mn
        (by simpa [ho] using hk) (by simpa using hn) f c (η n) C hc (by simpa using h0)
        hp.le hp1.le en u.le (by exact ee.le) Cp zero
        (fun t l r h=>by simpa [d] using major t l r h) E1 (by simpa using E2)
      simpa [e,R,d] using A
    | true=>
      have A:=biased_odd_operational_upper_domain p μ F k s ms (biased_marginal_implies_moments p μ F k M) mn
        (by simpa [ho] using hk) (by simpa using hn) f c (η n) C D hc (by simpa using h0)
        hp.le hp1.le en u.le (by exact ee.le) H zero major E1 (by simpa using E2)
      simpa [e,R] using A
  have Q:=biased_scaled_choose_bound n (s+1) h0 (p*(1-p)) ((1-e n)^2) _ (R n)
    (mul_nonneg hp.le (sub_nonneg.mpr hp1.le)) (sq_pos_of_pos ee) Hfin
  have q:=Q.trans (le_of_lt z)
  convert q using 1 <;> unfold B <;> ring
#print axioms biased_macro_eta_zero
#print axioms biased_scaled_choose_bound
#print axioms biased_affine_eventual_upper
end
end DecisionDispatch
