import MathProofs.DecisionDispatchPublicManyPattern
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P I:Type} [Fintype P] [DecidableEq P] [Fintype I]
theorem public_many_realization (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (b:(P→Bool)→ℝ) (w t:(P→Bool)→I→ℝ)
    (wn:∀ z i,0≤w z i) (hl:∀ z i,-p≤t z i) (hu:∀ z i,t z i≤1-p)
    (bal:odd=true→∑ z,publicManyProb p z*(∑ i,w z i*(t z i)^(2*s+1))=0)
    (cap:∀ z,b z<(s.factorial:ℝ)*(p*(1-p))^s)
    (pool:∑ z,publicManyProb p z*(publicManyTailCost s w t z-b z)=0)
    (slice:odd=true→∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(publicManyTailCost s w t z-b z))=0):
    ∃ x:(P→Bool)→SignedCenter s⊕Bool→ℝ,∃ a:(P→Bool)→ℕ→SignedCenter s⊕Bool→ℝ,
      ∀ᶠ n:ℕ in atTop,0<n∧(∀ z i,publicManyCounts p s (x z) (t z) n i≤n)∧
      (∀ z (v:ManyState s I×Equiv.Perm (Fin n)),0≤biasedOrbitMass (publicManyWeights s (a z) (w z) n) v)∧
      (∀ z,∑ v:ManyState s I×Equiv.Perm (Fin n),biasedOrbitMass (publicManyWeights s (a z) (w z) n) v=1)∧
      biasedMarginal p
        (publicManyMass p (fun z=>biasedOrbitMass (J:=Fin n) (publicManyWeights s (a z) (w z) n)))
        (publicManyFact (fun z=>biasedOrbitFact (publicManyFacts p s (x z) (t z) n))) (publicBitOrder s odd):=by
  obtain ⟨x,a,A⟩:=public_many_branch_count_exact p hp hp1 s hs odd (publicManyProb p) b
    (fun z=>(public_many_prob_pos p hp hp1 z).le) w t wn hl hu bal cap
  refine ⟨x,a,?_⟩
  filter_upwards [A] with n H
  obtain ⟨hn,mn,co,M⟩:=H
  let μ(z:P→Bool):=publicManyWeights s (a z) (w z) n
  let F(z:P→Bool):=publicManyFacts p s (x z) (t z) n
  refine ⟨hn,co,fun z v=>biased_orbit_mass_nonneg (μ z) (mn z) v,?_,?_⟩
  · intro z
    apply (biased_orbit_marginal_of_power_match p n 0 (μ z) (F z) ?_).1
    apply biased_unnormalize_moments p n 0 hn
    intro j hj
    have J:j=0:=by omega
    subst j
    change publicManyCountMoment p s 0 n (x z) (a z) (w z) (t z)=publicBitIIDMoment p 0 n
    rw [M z 0 (by omega)]
    exact public_many_branch_low p s 0 n odd (publicManyProb p) b w t z (by omega)
  · apply public_many_orbit_joint p hp hp1 n _ hn μ F
    intro S y j h
    have K:publicBitOrder s odd≤2*s+1:=by cases odd <;> simp [publicBitOrder]
    change (∑ z,publicManyProb p z*marginalMatch S z y*
      publicManyCountMoment p s j n (x z) (a z) (w z) (t z))=_
    simp_rw [M _ j (by omega)]
    exact public_many_pattern_count_exact p s n odd b w t pool slice S y j h
#print axioms public_many_realization
end
end DecisionDispatch
