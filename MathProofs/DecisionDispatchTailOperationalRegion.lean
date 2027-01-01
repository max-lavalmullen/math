import MathProofs.DecisionDispatchTailPayoffAttainment
namespace DecisionDispatch
open Filter Finset Topology
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω] [DecidableEq Ω]
theorem orbit_any_payoff_preserved (μ:Ω→ℝ) (F:Ω→J→Bool) (f:ℝ→ℝ):
    (∑ w:Ω×(Equiv.Perm J)×Bool,orbitMass (J:=J) μ w*f (factMagnitude (orbitFact F w)))
      =∑ ω,μ ω*f (factMagnitude (F ω)):=by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,orbit_magnitude_preserved,orbitMass,Fintype.sum_bool]
  apply sum_congr rfl;intro ω _
  rw [sum_const,card_univ,nsmul_eq_mul]
  have P:0<(Fintype.card (Equiv.Perm J):ℝ):=by exact_mod_cast Fintype.card_pos (α:=Equiv.Perm J)
  field_simp <;> ring
/-- Realization preserves the entire distribution of magnitudes, not only
the expected score for one specific decision. -/
theorem realize_full_magnitude_law (μ:Ω→ℝ) (K:Ω→ℝ) (k:ℕ)
    (mn:∀ ω,0≤μ ω) (ms:∑ ω,μ ω=1)
    (grid:∀ ω,∃ j:ℕ,j≤Fintype.card J∧K ω=|(Fintype.card J:ℝ)-2*(j:ℝ)|)
    (moment:∀ p:ℕ,p≤k→Even p→(∑ ω,μ ω*(K ω)^p)=iidMagnitudeMoment p J):
    ∃ (ν:Ω×(Equiv.Perm J)×Bool→ℝ) (G:Ω×(Equiv.Perm J)×Bool→J→Bool),
      (∀ w,0≤ν w)∧(∑ w,ν w=1)∧marginalUniform ν G k∧
      ∀ f:ℝ→ℝ,(∑ w,ν w*f (factMagnitude (G w)))=∑ ω,μ ω*f (K ω):=by
  classical
  have H(ω:Ω):∃ x:J→Bool,factMagnitude x=K ω:=(fact_magnitude_lattice (J:=J) (K ω)).mpr (grid ω)
  choose F hF using H
  have M(p:ℕ)(hp:p≤k)(ev:Even p):
      (∑ ω,μ ω*(∑ i,bitSign (F ω i))^p)=∑ x:J→Bool,uniformFacts x*(∑ i,bitSign (x i))^p:=by
    have A:=moment p hp ev
    simp_rw [←hF] at A
    unfold iidMagnitudeMoment factMagnitude at A
    simp_rw [ev.pow_abs] at A
    exact A
  obtain ⟨pn,ps,mu⟩:=realize_matching_even_moments μ F k mn ms M
  refine ⟨orbitMass μ,orbitFact F,pn,ps,mu,?_⟩
  intro f
  rw [orbit_any_payoff_preserved μ F f]
  simp_rw [hF]
variable {I L:Type} [Fintype I] [DecidableEq I] [Fintype L]
/-- The same operational fact law can approximate an entire vector of
localized macroscopic tail payoffs at the sharp fourth-order scale. -/
theorem fourth_operational_tail_region_attain (k:ℕ) (hk:4≤k) (hku:k≤5)
    (w θ:I→ℝ) (wn:∀ i,0≤w i)
    (hθ:∀ i,0<θ i) (hθ1:∀ i,θ i≤1) (budget:∑ i,w i*(θ i)^4<2)
    (f:L→ℝ→ℝ) (fcont:∀ l,Continuous (f l)) (c ε:ℝ) (hc:0<c) (he:0<ε)
    (zero:∀ l t,t<c→f l t=0):
    ∀ᶠ n:ℕ in atTop,
      ∃ (ν:(Fin 3⊕I)×(Equiv.Perm (Fin n))×Bool→ℝ)
        (G:(Fin 3⊕I)×(Equiv.Perm (Fin n))×Bool→Fin n→Bool),
      (∀ w,0≤ν w)∧(∑ w,ν w=1)∧marginalUniform ν G k∧
      ∀ l, |(n:ℝ)^2*(∑ i,ν i*f l (factMagnitude (G i)/(n:ℝ)))-(∑ i,w i*f l (θ i))|<ε:=by
  filter_upwards [fourth_tail_payoffs_attain w θ wn hθ hθ1 budget f fcont c ε hc he zero,eventually_ge_atTop (4:ℕ)] with n H hn
  obtain ⟨p,pn,ps,p2,p4,P⟩:=H
  let K:Fin 3⊕I→ℝ:=Sum.elim (![residualNode 0 n,residualNode 1 n,residualNode 4 n]) (fun i=>tailNode (θ i) n)
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have n4:4≤(n:ℝ):=by exact_mod_cast hn
  have Gs(x:ℝ)(hx:0≤x)(hxn:x≤(n:ℝ)):
      ∃ j:ℕ,j≤n∧residualNode x n=|(n:ℝ)-2*(j:ℝ)|:=by
    have Z:Real.sqrt ((n:ℝ)*x)≤(n:ℝ):=by
      nlinarith [Real.sq_sqrt (mul_nonneg np.le hx),Real.sqrt_nonneg ((n:ℝ)*x),mul_le_mul_of_nonneg_left hxn np.le]
    have U:=round_magnitude_bounds n _ (Real.sqrt_nonneg _) Z
    exact ⟨_,U.2.2.1,U.2.2.2⟩
  have Gt(i:I):∃ j:ℕ,j≤n∧tailNode (θ i) n=|(n:ℝ)-2*(j:ℝ)|:=by
    have U:=round_magnitude_bounds n _ (mul_nonneg (hθ i).le np.le) (by nlinarith [hθ1 i])
    exact ⟨_,U.2.2.1,U.2.2.2⟩
  have grid(i:Fin 3⊕I):∃ j:ℕ,j≤Fintype.card (Fin n)∧K i=|(Fintype.card (Fin n):ℝ)-2*(j:ℝ)|:=by
    simp only [Fintype.card_fin]
    cases i with
    | inr i=>exact Gt i
    | inl i=>
      fin_cases i
      · exact Gs 0 (by norm_num) np.le
      · exact Gs 1 (by norm_num) (by linarith)
      · exact Gs 4 (by norm_num) n4
  have moments:∀ z:ℕ,z≤k→Even z→(∑ i,p i*(K i)^z)=iidMagnitudeMoment z (Fin n):=by
    intro z hz ev
    have Z:z=0∨z=2∨z=4:=by obtain ⟨j,hj⟩:=ev;omega
    rcases Z with w|w|w
    · subst z;unfold iidMagnitudeMoment;simp [ps,uniform_facts_sum]
    · subst z;rw [iid_magnitude_second];simpa [K] using p2
    · subst z;rw [iid_magnitude_fourth];simpa [K] using p4
  obtain ⟨ν,G,νn,νs,GM,V⟩:=realize_full_magnitude_law p K k pn ps grid moments
  refine ⟨ν,G,νn,νs,GM,?_⟩
  intro l
  have Q:=V (fun x=>f l (x/(n:ℝ)))
  rw [Q]
  exact P l
#print axioms orbit_any_payoff_preserved
#print axioms realize_full_magnitude_law
#print axioms fourth_operational_tail_region_attain
end
end DecisionDispatch
