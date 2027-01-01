import MathProofs.DecisionDispatchEvenReadout
import MathProofs.DecisionDispatchKrawtchoukScaled
import MathProofs.DecisionDispatchGridLimits
import Mathlib.Data.Nat.Choose.Bounds
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- Universal upper envelope for payoffs localized at macroscopic fact
magnitudes. The payoff need not be nonnegative or continuous. -/
theorem tail_region_pointwise (s:ℕ) (hs:s≤Fintype.card J) (hn:0<Fintype.card J)
    (f:ℝ→ℝ) (c C η:ℝ) (hc:0<c) (hC:0≤C)
    (hη:0≤η) (hη1:η≤1)
    (he:1/(c^2*(Fintype.card J:ℝ))≤η) (small:walshErr s*η<1)
    (zero:∀ θ:ℝ,θ<c→f θ≤0)
    (bound:∀ θ:ℝ,0≤θ→θ≤1→f θ≤C*θ^(2*s)):
    ∀ x:J→Bool,f (factMagnitude x/(Fintype.card J:ℝ))≤
      (C/(Fintype.card J:ℝ)^(2*s))*(s.factorial:ℝ)^2/(1-walshErr s*η)^2*(levelWalsh s x)^2:=by
  intro x
  let n:ℝ:=Fintype.card J
  let a:=∑ i:J,bitSign (x i)
  have N:0<n:=by dsimp [n];exact_mod_cast hn
  have ak:factMagnitude x=|a|:=rfl
  have B:=fact_magnitude_bounds x
  have θ0:0≤factMagnitude x/n:=div_nonneg B.1 N.le
  have θ1:factMagnitude x/n≤1:=(div_le_iff₀ N).mpr (by simpa [n] using B.2)
  by_cases h:factMagnitude x/n<c
  · exact (zero _ h).trans (by positivity)
  · have K:c*n≤|a|:=by rw [←ak];exact (le_div_iff₀ N).mp (le_of_not_gt h)
    have an:a≠0:=abs_pos.mp ((mul_pos hc N).trans_le K)
    have sq:(c*n)^2≤a^2:=by rw [←sq_abs a];nlinarith [mul_nonneg hc.le N.le]
    have E:n/a^2≤η:=by
      calc
        _≤n/(c*n)^2:=div_le_div_of_nonneg_left N.le (sq_pos_of_pos (mul_pos hc N)) sq
        _=1/(c^2*n):=by field_simp [hc.ne',N.ne'] <;> ring
        _≤η:=he
    have H:=scaled_walsh_relative s x hs a rfl an η hη hη1 E
    have p:0<1-walshErr s*η:=by linarith
    have lower:1-walshErr s*η≤scaledWalsh s x/a^s:=by
      have T:=neg_abs_le (scaledWalsh s x/a^s-1)
      linarith
    have S:(1-walshErr s*η)^2≤(scaledWalsh s x/a^s)^2:=by nlinarith [p.le.trans lower]
    rw [div_pow] at S
    have ap2:0<(a^s)^2:=sq_pos_of_ne_zero (pow_ne_zero _ an)
    have T:(1-walshErr s*η)^2*(a^s)^2≤(scaledWalsh s x)^2:=(le_div_iff₀ ap2).mp S
    have V:(factMagnitude x)^(2*s)=(a^s)^2:=by
      rw [ak,pow_mul,sq_abs,←pow_mul,←pow_mul]
      congr 1
      omega
    calc
      _≤C*(factMagnitude x/n)^(2*s):=bound _ θ0 θ1
      _=(C/n^(2*s))*(a^s)^2:=by rw [div_pow,V];ring
      _≤(C/n^(2*s))*((scaledWalsh s x)^2/(1-walshErr s*η)^2):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (le_div_iff₀ (sq_pos_of_pos p)).mpr
        linarith
      _=_:=by unfold scaledWalsh;ring
/-- Sharp coefficient for macroscopic tail-payoff expectation, valid at
every finite dimension above the explicit cutoff. -/
theorem tail_region_expectation (s k:ℕ) (hk:2*s≤k) (hs:s≤Fintype.card J)
    (hn:0<Fintype.card J) (f:ℝ→ℝ) (c C η:ℝ) (hc:0<c) (hC:0≤C)
    (hη:0≤η) (hη1:η≤1) (he:1/(c^2*(Fintype.card J:ℝ))≤η)
    (small:walshErr s*η<1) (zero:∀ θ:ℝ,θ<c→f θ≤0)
    (bound:∀ θ:ℝ,0≤θ→θ≤1→f θ≤C*θ^(2*s))
    (μ:Ω→ℝ) (F:Ω→J→Bool) (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1)
    (M:marginalUniform μ F k):
    (Fintype.card J:ℝ)^s*(∑ i,μ i*f (factMagnitude (F i)/(Fintype.card J:ℝ)))
      ≤C*(s.factorial:ℝ)/(1-walshErr s*η)^2:=by
  let n:ℝ:=Fintype.card J
  have N:0<n:=by dsimp [n];exact_mod_cast hn
  let D:ℝ:=C/n^(2*s)*(s.factorial:ℝ)^2/(1-walshErr s*η)^2
  have dp:0≤D:=by unfold D;positivity
  have P:=tail_region_pointwise (J:=J) s hs hn f c C η hc hC hη hη1 he small zero bound
  have V: (∑ i,μ i*f (factMagnitude (F i)/n))≤D*(Nat.choose (Fintype.card J) s:ℝ):=by
    calc
      _≤∑ i,μ i*(D*(levelWalsh s (F i))^2):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (P (F i)) (mn i)
      _=D*(Nat.choose (Fintype.card J) s:ℝ):=by
        simp_rw [show ∀ i:Ω,μ i*(D*(levelWalsh s (F i))^2)=D*(μ i*(levelWalsh s (F i))^2) by intro;ring,←mul_sum]
        rw [level_walsh_norm μ F k s ms (marginals_imply_moments μ F k M) hk]
  have B:(Nat.choose (Fintype.card J) s:ℝ)≤n^s/(s.factorial:ℝ):=by
    simpa [n] using (Nat.choose_le_pow_div (α:=ℝ) s (Fintype.card J))
  have W:0<(s.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos s
  calc
    _≤n^s*(D*(Nat.choose (Fintype.card J) s:ℝ)):=mul_le_mul_of_nonneg_left V (by positivity)
    _≤n^s*(D*(n^s/(s.factorial:ℝ))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B dp) (by positivity)
    _=_:=by
      have X:1-walshErr s*η≠0:=by linarith
      unfold D
      rw [pow_mul]
      field_simp [N.ne',W.ne',X,pow_ne_zero _ X]
      <;> ring
/-- Uniform limsup bound for every fixed marginal order and every localized
payoff; law and hidden-label space may change arbitrarily with dimension. -/
theorem tail_region_eventual_upper (s k:ℕ) (hk:2*s≤k) (f:ℝ→ℝ)
    (c C ε:ℝ) (hc:0<c) (hC:0≤C) (he:0<ε)
    (zero:∀ θ:ℝ,θ<c→f θ≤0)
    (bound:∀ θ:ℝ,0≤θ→θ≤1→f θ≤C*θ^(2*s)):
    ∀ᶠ n:ℕ in atTop, ∀ (Ω:Type) [Fintype Ω] (μ:Ω→ℝ) (F:Ω→Fin n→Bool)
      (mn:∀ i,0≤μ i) (ms:∑ i,μ i=1) (M:marginalUniform μ F k),
      (n:ℝ)^s*(∑ i,μ i*f (factMagnitude (F i)/(n:ℝ)))≤C*(s.factorial:ℝ)+ε:=by
  let η(n:ℕ):ℝ:=1/(c^2*(n:ℝ))
  have E:Tendsto η atTop (𝓝 0):=by
    have T:=nat_real_inv_zero.const_mul (1/c^2)
    simp only [mul_zero] at T
    apply T.congr
    intro n
    unfold η
    ring
  have W:=E.const_mul (walshErr s)
  simp only [mul_zero] at W
  have S:=W.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  have O:=E.eventually_lt (tendsto_const_nhds (x:=(1:ℝ))) (by norm_num)
  have P: Tendsto (fun n=>C*(s.factorial:ℝ)/(1-walshErr s*η n)^2) atTop (𝓝 (C*(s.factorial:ℝ))):=by
    have H:=(tendsto_const_nhds (x:=C*(s.factorial:ℝ))).div (((tendsto_const_nhds (x:=(1:ℝ))).sub W).pow 2) (by norm_num : ((1:ℝ)-0)^2≠0)
    simp only [sub_zero,one_pow,div_one] at H
    exact H
  have L:=P.eventually_lt (tendsto_const_nhds (x:=C*(s.factorial:ℝ)+ε)) (by linarith)
  filter_upwards [eventually_ge_atTop s,eventually_gt_atTop (0:ℕ),S,O,L] with n hn h0 sm oo ll
  intro Ω _ μ F mn ms M
  have Q:=tail_region_expectation (J:=Fin n) s k hk (by simpa using hn) (by simpa using h0) f c C (η n) hc hC
    (by unfold η;positivity) oo.le (by simp [η]) sm zero bound μ F mn ms M
  simpa using Q.trans ll.le
#print axioms tail_region_pointwise
#print axioms tail_region_expectation
#print axioms tail_region_eventual_upper
end
end DecisionDispatch
