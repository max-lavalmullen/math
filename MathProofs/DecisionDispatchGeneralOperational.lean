import MathProofs.DecisionDispatchGeneralTailRealization
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {I L:Type} [Fintype I] [DecidableEq I] [Fintype L]
theorem residual_eventual_grid (x:ℝ) (hx:0≤x):
    ∀ᶠ n:ℕ in atTop,∃ j:ℕ,j≤n∧residualNode x n=|(n:ℝ)-2*(j:ℝ)|:=by
  obtain ⟨m,hm⟩:=exists_nat_ge x
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have N:0<(n:ℝ):=by exact_mod_cast hn0
  have xle:x≤(n:ℝ):=hm.trans (by exact_mod_cast hn)
  have Z:Real.sqrt ((n:ℝ)*x)≤(n:ℝ):=by
    nlinarith [Real.sq_sqrt (mul_nonneg N.le hx),Real.sqrt_nonneg ((n:ℝ)*x),mul_le_mul_of_nonneg_left xle N.le]
  have U:=round_magnitude_bounds n _ (Real.sqrt_nonneg _) Z
  exact ⟨_,U.2.2.1,U.2.2.2⟩
theorem tail_grid (θ:ℝ) (hθ:0≤θ) (hθ1:θ≤1) (n:ℕ):
    ∃ j:ℕ,j≤n∧tailNode θ n=|(n:ℝ)-2*(j:ℝ)|:=by
  have U:=round_magnitude_bounds n (θ*(n:ℝ)) (mul_nonneg hθ (by positivity)) (by nlinarith)
  exact ⟨_,U.2.2.1,U.2.2.2⟩
/-- All localized continuous payoffs are jointly approximated at the
sharp scale by an exact finite parity-grid law. -/
theorem general_tail_payoffs_attain (s:ℕ) (hs:0<s) (w θ:I→ℝ) (wn:∀ i,0≤w i)
    (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (hb:0<∑ i,w i*(θ i)^(2*s)) (hb1:∑ i,w i*(θ i)^(2*s)<(s.factorial:ℝ))
    (f:L→ℝ→ℝ) (fc:∀ l,Continuous (f l)) (c ε:ℝ) (hc:0<c) (he:0<ε)
    (zero:∀ l t,t<c→f l t=0):
    ∀ᶠ n:ℕ in atTop,∃ p:((Fin s⊕Fin (s+1))⊕I)→ℝ,
      (∀ i,0≤p i)∧(∑ i,p i=1)∧
      (∀ j:ℕ,j≤s→∑ i,p i*(generalTailNode s n θ i)^(2*j)=iidMagnitudeMoment (2*j) (Fin n))∧
      ∀ l, |(n:ℝ)^s*(∑ i,p i*f l (generalTailNode s n θ i/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
  have H:=general_tail_exact_moments s hs w θ wn hθ hθ1 hb hb1
  have R:∀ᶠ n:ℕ in atTop,∀ i:Fin s⊕Fin (s+1),residualNode (mixedNode s i) n/(n:ℝ)<c:=
    Filter.eventually_all.mpr fun i=>(residual_normalized_zero _ (mixed_node_nonneg s i)).eventually_lt (tendsto_const_nhds (x:=c)) hc
  have Lm(l:L):Tendsto (fun n:ℕ=>∑ i,w i*f l (tailNode (θ i) n/(n:ℝ)))
      atTop (𝓝 (∑ i,w i*f l (θ i))):=by
    exact tendsto_finset_sum (univ:Finset I) (fun i _=>
      ((fc l).continuousAt.tendsto.comp (tail_round_limit (θ i) (hθ i) (hθ1 i))).const_mul (w i))
  have all:∀ᶠ n:ℕ in atTop,∀ l:L,|(∑ i,w i*f l (tailNode (θ i) n/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=
    Filter.eventually_all.mpr fun l=>by
      have T:=((Lm l).sub (tendsto_const_nhds (x:=∑ i,w i*f l (θ i)))).abs
      simp only [sub_self,abs_zero] at T
      exact T.eventually_lt (tendsto_const_nhds (x:=ε)) he
  filter_upwards [H,R,all,eventually_gt_atTop (0:ℕ)] with n hh rr al hn
  obtain ⟨p,pn,ps,pt,pm⟩:=hh
  refine ⟨p,pn,ps,pm,?_⟩
  intro l
  have E:(n:ℝ)^s*(∑ i,p i*f l (generalTailNode s n θ i/(n:ℝ)))=
    ∑ i,w i*f l (tailNode (θ i) n/(n:ℝ)):=by
    rw [Fintype.sum_sum_type]
    have Q:(∑ i:Fin s⊕Fin (s+1),p (Sum.inl i)*f l (generalTailNode s n θ (Sum.inl i)/(n:ℝ)))=0:=by
      apply sum_eq_zero;intro i _
      rw [show generalTailNode s n θ (Sum.inl i)=residualNode (mixedNode s i) n from rfl,zero l _ (rr i),mul_zero]
    rw [Q,zero_add,mul_sum]
    apply sum_congr rfl;intro i _
    rw [pt]
    change (n:ℝ)^s*(w i/(n:ℝ)^s*f l (tailNode (θ i) n/(n:ℝ)))=_
    field_simp [show (n:ℝ)≠0 by positivity]
  rw [E]
  exact al l
/-- Full operational realization by an actual deterministic fact map
and finite probability law, for both adjacent marginal orders. -/
theorem general_operational_tail_region_attain (s k:ℕ) (hs:0<s) (hk:2*s≤k) (hku:k≤2*s+1)
    (w θ:I→ℝ) (wn:∀ i,0≤w i) (hθ:∀ i,0≤θ i) (hθ1:∀ i,θ i≤1)
    (hb:0<∑ i,w i*(θ i)^(2*s)) (hb1:∑ i,w i*(θ i)^(2*s)<(s.factorial:ℝ))
    (f:L→ℝ→ℝ) (fc:∀ l,Continuous (f l)) (c ε:ℝ) (hc:0<c) (he:0<ε)
    (zero:∀ l t,t<c→f l t=0):
    ∀ᶠ n:ℕ in atTop,
      ∃ (ν:(((Fin s⊕Fin (s+1))⊕I)×(Equiv.Perm (Fin n))×Bool)→ℝ)
        (G:(((Fin s⊕Fin (s+1))⊕I)×(Equiv.Perm (Fin n))×Bool)→Fin n→Bool),
      (∀ i,0≤ν i)∧(∑ i,ν i=1)∧marginalUniform ν G k∧
      ∀ l, |(n:ℝ)^s*(∑ i,ν i*f l (factMagnitude (G i)/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
  have H:=general_tail_payoffs_attain s hs w θ wn hθ hθ1 hb hb1 f fc c ε hc he zero
  have R:∀ᶠ n:ℕ in atTop,∀ i:Fin s⊕Fin (s+1),∃ j:ℕ,j≤n∧residualNode (mixedNode s i) n=|(n:ℝ)-2*(j:ℝ)|:=
    Filter.eventually_all.mpr fun i=>residual_eventual_grid _ (mixed_node_nonneg s i)
  filter_upwards [H,R] with n hh rr
  obtain ⟨p,pn,ps,pm,P⟩:=hh
  have grid(i:(Fin s⊕Fin (s+1))⊕I):∃ j:ℕ,j≤Fintype.card (Fin n)∧generalTailNode s n θ i=|(Fintype.card (Fin n):ℝ)-2*(j:ℝ)|:=by
    simp only [Fintype.card_fin]
    cases i with
    | inl i=>exact rr i
    | inr i=>exact tail_grid _ (hθ i) (hθ1 i) n
  have M(z:ℕ)(hz:z≤k)(ev:Even z):∑ i,p i*(generalTailNode s n θ i)^z=iidMagnitudeMoment z (Fin n):=by
    obtain ⟨j,hj⟩:=ev
    have jle:j≤s:=by omega
    rw [show z=2*j by omega]
    exact pm j jle
  obtain ⟨ν,G,νn,νs,GM,V⟩:=realize_full_magnitude_law p (generalTailNode s n θ) k pn ps grid M
  exact ⟨ν,G,νn,νs,GM,fun l=>by rw [V (fun x=>f l (x/(n:ℝ)))];exact P l⟩
#print axioms residual_eventual_grid
#print axioms tail_grid
#print axioms general_tail_payoffs_attain
#print axioms general_operational_tail_region_attain
end
end DecisionDispatch
