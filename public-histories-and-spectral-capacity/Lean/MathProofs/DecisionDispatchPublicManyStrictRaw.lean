import MathProofs.DecisionDispatchPublicManyCompletion
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P I:Type} [Fintype P] [DecidableEq P] [Fintype I]
/-- Exact joint k-wise independence simultaneously with every prescribed
raw macroscopic atom in every public history. The additional endpoint is
unselected; its weight is the minimum total signed balancing cost. -/
theorem public_many_strict_raw (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (w t:(P→Bool)→I→ℝ)
    (wn:∀ z i,0≤w z i) (hl:∀ z i,-p≤t z i) (hu:∀ z i,t z i≤1-p)
    (cap:(∑ z,publicManyProb p z*publicManyTailCost s w t z)+
      (if odd then max ((∑ z,publicManyProb p z*(∑ i,w z i*(t z i)^(2*s+1)))/p)
      (-(∑ z,publicManyProb p z*(∑ i,w z i*(t z i)^(2*s+1)))/(1-p)) else 0)<(s.factorial:ℝ)*(p*(1-p))^s)
    (slice:odd=true→∀ i v,publicManySlice i v (fun z=>publicManyProb p z*publicManyTailCost s w t z)<
      (s.factorial:ℝ)*(p*(1-p))^s*bernProb p v):
    ∃ u:ℝ,∃ v:(P→Bool)→ℝ,∃ x:(P→Bool)→SignedCenter s⊕Bool→ℝ,
      ∃ a:(P→Bool)→ℕ→SignedCenter s⊕Bool→ℝ,
      let W:=fun z=>Sum.elim (w z) (fun _:Unit=>v z)
      let T:=fun z=>Sum.elim (t z) (fun _:Unit=>u)
      ∀ᶠ n:ℕ in atTop,0<n∧
      (∀ z i,publicManyCounts p s (x z) (T z) n i≤n)∧
      (∀ z (r:ManyState s (I⊕Unit)×Equiv.Perm (Fin n)),0≤biasedOrbitMass (publicManyWeights s (a z) (W z) n) r)∧
      (∀ z,∑ r:ManyState s (I⊕Unit)×Equiv.Perm (Fin n),biasedOrbitMass (publicManyWeights s (a z) (W z) n) r=1)∧
      biasedMarginal p
        (publicManyMass p (fun z=>biasedOrbitMass (J:=Fin n) (publicManyWeights s (a z) (W z) n)))
        (publicManyFact (fun z=>biasedOrbitFact (publicManyFacts p s (x z) (T z) n))) (publicBitOrder s odd):=by
  obtain ⟨u,v,d,ul,uu,vn,dc,bal,sl,po⟩:=public_many_complete p hp hp1 s odd w t _ cap slice
  let W:=fun z=>Sum.elim (w z) (fun _:Unit=>v z)
  let T:=fun z=>Sum.elim (t z) (fun _:Unit=>u)
  have N(z:P→Bool)(i:I⊕Unit):0≤W z i:=by cases i with
    | inl i=>exact wn z i
    | inr i=>exact vn z
  have L(z:P→Bool)(i:I⊕Unit):-p≤T z i:=by cases i with
    | inl i=>exact hl z i
    | inr i=>exact ul
  have U(z:P→Bool)(i:I⊕Unit):T z i≤1-p:=by cases i with
    | inl i=>exact hu z i
    | inr i=>exact uu
  obtain ⟨x,a,A⟩:=public_many_realization p hp hp1 s hs odd d W T N L U bal dc po (fun h i b=>sl i b h)
  exact ⟨u,v,x,a,A⟩
#print axioms public_many_strict_raw
end
end DecisionDispatch
