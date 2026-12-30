import MathProofs.DecisionStoppingTimingHorizonModel
namespace DecisionStoppingTiming.Horizon
open Finset DecisionStoppingTiming.General
noncomputable section
universe u
variable {X:Type u} [Fintype X]

structure PrefixNode (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ) (n:ℕ) where
  j₀ : History X n→ℝ
  j₁ : History X n→ℝ
  nonneg0 : ∀ x,0≤j₀ x
  nonneg1 : ∀ x,0≤j₁ x
  mass0 : mass j₀=p₀
  mass1 : mass j₁=p₁
  value : bayes j₀ j₁=prefixValue a₀ a₁ n

theorem extension_exists (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁)
    (n:ℕ) (P:PrefixNode a₀ a₁ p₀ p₁ n):
    ∃ Q:PrefixNode a₀ a₁ p₀ p₁ (n+1),
      Joint P.j₀ (a₀ (n+1)) (fun x y=>Q.j₀ (x,y)) ∧
      Joint P.j₁ (a₁ (n+1)) (fun x y=>Q.j₁ (x,y)):=by
  obtain ⟨q₀,q₁,J₀,J₁,V⟩:=least_favorable_joint P.j₀ P.j₁ (a₀ (n+1)) (a₁ (n+1))
    P.nonneg0 P.nonneg1 (A₀ _) (A₁ _) (P.mass0.trans (E₀ _).symm) (P.mass1.trans (E₁ _).symm)
  let Q:PrefixNode a₀ a₁ p₀ p₁ (n+1):={
    j₀:=fun z=>q₀ z.1 z.2
    j₁:=fun z=>q₁ z.1 z.2
    nonneg0:=fun z=>J₀.1 z.1 z.2
    nonneg1:=fun z=>J₁.1 z.1 z.2
    mass0:=by
      change mass (fun z:History X n×X=>q₀ z.1 z.2)=p₀
      rw [product_mass];simp only [J₀.2.1];exact P.mass0
    mass1:=by
      change mass (fun z:History X n×X=>q₁ z.1 z.2)=p₁
      rw [product_mass];simp only [J₁.2.1];exact P.mass1
    value:=by
      change bayes (fun z:History X n×X=>q₀ z.1 z.2) (fun z:History X n×X=>q₁ z.1 z.2)=_
      rw [product_bayes];change jointBayes q₀ q₁=_
      rw [V,P.value];rfl }
  exact ⟨Q,J₀,J₁⟩

def coherentNodes (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁):
    ∀ n,PrefixNode a₀ a₁ p₀ p₁ n
  | 0 => ⟨a₀ 0,a₁ 0,A₀ 0,A₁ 0,E₀ 0,E₁ 0,rfl⟩
  | n+1 => Classical.choose (extension_exists a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁ n
      (coherentNodes a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁ n))

/-- One family of marginals of an actual finite joint at every horizon,
with no branch-dependent adversarial reselection. -/
theorem coherent_family (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁):
    ∃ j₀ j₁:∀ k,History X k→ℝ,
      j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y))) ∧
      (∀ k x,0≤j₀ k x) ∧ (∀ k x,0≤j₁ k x) ∧
      (∀ k,mass (j₀ k)=p₀) ∧ (∀ k,mass (j₁ k)=p₁) ∧
      (∀ k,bayes (j₀ k) (j₁ k)=prefixValue a₀ a₁ k):=by
  let f:=coherentNodes a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁
  refine ⟨fun k=>(f k).j₀,fun k=>(f k).j₁,rfl,rfl,?_,?_,fun k=>(f k).nonneg0,
    fun k=>(f k).nonneg1,fun k=>(f k).mass0,fun k=>(f k).mass1,fun k=>(f k).value⟩
  · intro k
    exact (Classical.choose_spec (extension_exists a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁ k (f k))).1
  · intro k
    exact (Classical.choose_spec (extension_exists a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁ k (f k))).2

/-- For nondecreasing costs the best precommitted marginal source dominates
each prefix Bayes accuracy minus that prefix's delay cost, on one coupling. -/
theorem prefix_benchmark (a₀ a₁:ℕ→X→ℝ) (d:ℕ→ℝ) (b:ℝ)
    (D:∀ k,d k≤d (k+1))
    (B:∀ k,2*bayes (a₀ k) (a₁ k)-1-d k≤b):
    ∀ k,2*prefixValue a₀ a₁ k-1≤b+d k:=by
  intro k
  induction k with
  | zero =>
    change 2*bayes (a₀ 0) (a₁ 0)-1≤b+d 0
    linarith only [B 0]
  | succ k ih =>
    change 2*max (prefixValue a₀ a₁ k) (bayes (a₀ (k+1)) (a₁ (k+1)))-1≤b+d (k+1)
    rcases le_total (prefixValue a₀ a₁ k) (bayes (a₀ (k+1)) (a₁ (k+1))) with H|H
    · rw [max_eq_right H];linarith only [B (k+1)]
    · rw [max_eq_left H];linarith only [ih,D k]

theorem robust_horizon_upper (a₀ a₁:ℕ→X→ℝ) (p₀ p₁:ℝ)
    (A₀:∀ k x,0≤a₀ k x) (A₁:∀ k x,0≤a₁ k x)
    (E₀:∀ k,mass (a₀ k)=p₀) (E₁:∀ k,mass (a₁ k)=p₁) (T:p₀+p₁=1)
    (n:ℕ) (N:0<n) (d:ℕ→ℝ) (D:∀ k,0≤d k) (D0:d 0=0)
    (DM:∀ k,d k≤d (k+1)) (b:ℝ)
    (B:∀ k,2*bayes (a₀ k) (a₁ k)-1-d k≤b):
    ∃ j₀ j₁:∀ k,History X k→ℝ,
      j₀ 0=a₀ 0 ∧ j₁ 0=a₁ 0 ∧
      (∀ k,Joint (j₀ k) (a₀ (k+1)) (fun x y=>j₀ (k+1) (x,y))) ∧
      (∀ k,Joint (j₁ k) (a₁ (k+1)) (fun x y=>j₁ (k+1) (x,y))) ∧
      ∀ (w:∀ k,History X k→ℝ), (∀ k x,0≤w k x) → (∀ k x,stopped w k x≤1) →
        partialMass (hitMass j₀ j₁ w) n-(∑ k ∈ range (n+1),d k*stopProbability j₀ j₁ w k)-b
          ≤ (n:ℝ)/(2*(n+1)):=by
  obtain ⟨j₀,j₁,I₀,I₁,J₀,J₁,H₀,H₁,M₀,M₁,V⟩:=coherent_family a₀ a₁ p₀ p₁ A₀ A₁ E₀ E₁
  refine ⟨j₀,j₁,I₀,I₁,J₀,J₁,?_⟩
  intro w W WS
  apply actual_horizon_upper j₀ j₁ w W WS a₀ a₁ J₀ J₁ H₀ H₁ n N d D D0 b
  intro k _
  rw [certainty_identity,M₀ k,M₁ k,T,V k]
  exact prefix_benchmark a₀ a₁ d b DM B k

#print axioms coherent_family
#print axioms robust_horizon_upper
end
end DecisionStoppingTiming.Horizon
