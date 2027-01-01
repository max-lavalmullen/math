import MathProofs.DecisionDispatchFourthTailLimits
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {I L:Type} [Fintype I] [DecidableEq I] [Fintype L]
theorem residual_normalized_zero (x:ℝ) (hx:0≤x):
    Tendsto (fun n:ℕ=>residualNode x n/(n:ℝ)) atTop (𝓝 0):=by
  have T:=(residual_round_limit x hx).mul nat_real_inv_zero
  simp only [mul_zero] at T
  have V:=Real.continuous_sqrt.continuousAt.tendsto.comp T
  simp only [Function.comp_apply,Real.sqrt_zero] at V
  apply V.congr'
  obtain ⟨m,hm⟩:=exists_nat_ge x
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop m] with n hn hm2
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have nx:x≤(n:ℝ):=hm.trans (by exact_mod_cast hm2)
  have Q:0≤Real.sqrt ((n:ℝ)*x):=Real.sqrt_nonneg _
  have Q1:Real.sqrt ((n:ℝ)*x)≤(n:ℝ):=by
    nlinarith [Real.sq_sqrt (mul_nonneg N.le hx),mul_le_mul_of_nonneg_left nx N.le]
  have H:=round_magnitude_bounds n _ Q Q1
  have P:0≤residualNode x n:=Q.trans H.1
  have E: (roundMagnitude n (Real.sqrt ((n:ℝ)*x)))^2/(n:ℝ)*(1/(n:ℝ))=(residualNode x n/(n:ℝ))^2:=by
    unfold residualNode
    ring
  change Real.sqrt ((roundMagnitude n (Real.sqrt ((n:ℝ)*x)))^2/(n:ℝ)*(1/(n:ℝ)))=_
  rw [E,Real.sqrt_sq (div_nonneg P N.le)]
/-- Any finite family of continuous localized payoff tests simultaneously
converges to the desired finite macroscopic tail measure, via the same
exact four/five-wise law. -/
theorem fourth_tail_payoffs_attain (w θ:I→ℝ) (wn:∀ i,0≤w i)
    (hθ:∀ i,0<θ i) (hθ1:∀ i,θ i≤1) (budget:∑ i,w i*(θ i)^4<2)
    (f:L→ℝ→ℝ) (fcont:∀ l,Continuous (f l)) (c ε:ℝ) (hc:0<c) (he:0<ε)
    (zero:∀ l t,t<c→f l t=0):
    ∀ᶠ n:ℕ in atTop,∃ p:(Fin 3⊕I)→ℝ,(∀ i,0≤p i)∧(∑ i,p i=1)∧
      let K:Fin 3⊕I→ℝ:=Sum.elim (![residualNode 0 n,residualNode 1 n,residualNode 4 n]) (fun i=>tailNode (θ i) n)
      (∑ i,p i*(K i)^2)=n ∧ (∑ i,p i*(K i)^4)=(n:ℝ)^2+4*(Nat.choose n 2:ℝ) ∧
      ∀ l, |(n:ℝ)^2*(∑ i,p i*f l (K i/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
  have H:=mixture_eventual_exact_moments w θ wn (fun i=>(hθ i).le) hθ1 budget
  have Z0:=(residual_normalized_zero 0 (by norm_num)).eventually_lt (tendsto_const_nhds (x:=c)) hc
  have Z1:=(residual_normalized_zero 1 (by norm_num)).eventually_lt (tendsto_const_nhds (x:=c)) hc
  have Z4:=(residual_normalized_zero 4 (by norm_num)).eventually_lt (tendsto_const_nhds (x:=c)) hc
  have Lm(l:L):Tendsto (fun n:ℕ=>∑ i,w i*f l (tailNode (θ i) n/(n:ℝ))) atTop
      (𝓝 (∑ i,w i*f l (θ i))):=by
    have V:=tendsto_finset_sum (univ:Finset I) (fun i _=>
      ((fcont l).continuousAt.tendsto.comp (tail_round_limit (θ i) (hθ i).le (hθ1 i))).const_mul (w i))
    exact V
  have Le(l:L):∀ᶠ n:ℕ in atTop,|(∑ i,w i*f l (tailNode (θ i) n/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
    have T:=(Lm l).sub (tendsto_const_nhds (x:=∑ i,w i*f l (θ i)))
    have V:=T.abs
    simp only [sub_self,abs_zero] at V
    exact V.eventually_lt (tendsto_const_nhds (x:=ε)) he
  have all:∀ᶠ n:ℕ in atTop,∀ l:L,|(∑ i,w i*f l (tailNode (θ i) n/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=
    Filter.eventually_all.mpr Le
  filter_upwards [H,Z0,Z1,Z4,all,eventually_gt_atTop (0:ℕ)] with n hh z0 z1 z4 al hn
  obtain ⟨p,pn,ps,pe,p2,p4⟩:=hh
  refine ⟨p,pn,ps,p2,p4,?_⟩
  intro l
  let K:Fin 3⊕I→ℝ:=Sum.elim (![residualNode 0 n,residualNode 1 n,residualNode 4 n]) (fun i=>tailNode (θ i) n)
  have N:0<(n:ℝ):=by exact_mod_cast hn
  have E:(n:ℝ)^2*(∑ i,p i*f l (K i/(n:ℝ)))=∑ i,w i*f l (tailNode (θ i) n/(n:ℝ)):=by
    rw [Fintype.sum_sum_type,Fin.sum_univ_three]
    simp [K,zero l _ z0,zero l _ z1,zero l _ z4,pe,mul_sum]
    apply sum_congr rfl
    intro i _
    field_simp [N.ne'] <;> ring
  change |(n:ℝ)^2*(∑ i,p i*f l (K i/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε
  rw [E]
  exact al l
#print axioms residual_normalized_zero
#print axioms fourth_tail_payoffs_attain
end
end DecisionDispatch
