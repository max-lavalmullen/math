import MathProofs.DecisionDispatchPublicManyRows
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {P I J:Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype J] [DecidableEq J]
/-- Conditional signal rows are witnessed simultaneously on the same joint
law. Multiplication by the bit probability gives unconditional signal mass. -/
theorem public_many_signal_realization (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (d:(P→Bool)→ℝ) (w t:(P→Bool)→I→ℝ)
    (wn:∀ b i,0≤w b i) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p)
    (bal:odd=true→∑ b,publicManyProb p b*(∑ i,w b i*(t b i)^(2*s+1))=0)
    (cap:∀ b,d b<(s.factorial:ℝ)*(p*(1-p))^s)
    (pool:∑ z,publicManyProb p z*(publicManyTailCost s w t z-d z)=0)
    (slice:odd=true→∀ i v,publicManySlice i v (fun z=>publicManyProb p z*(publicManyTailCost s w t z-d z))=0)
    (label:(P→Bool)→I→Option J):
    ∃ x:(P→Bool)→SignedCenter s⊕Bool→ℝ,∃ a:(P→Bool)→ℕ→SignedCenter s⊕Bool→ℝ,
      (∀ᶠ n:ℕ in atTop,
        (∀ (b:P→Bool) (v:(ManyState s I)×Equiv.Perm (Fin n)),0≤biasedOrbitMass (publicManyWeights s (a b) (w b) n) v)∧
        (∀ b,∑ v:(ManyState s I)×Equiv.Perm (Fin n),biasedOrbitMass (publicManyWeights s (a b) (w b) n) v=1)∧
        biasedMarginal p
          (publicManyMass p (fun b=>biasedOrbitMass (J:=Fin n) (publicManyWeights s (a b) (w b) n)))
          (publicManyFact (fun b=>biasedOrbitFact (publicManyFacts p s (x b) (t b) n))) (publicBitOrder s odd)∧
        (∀ b v,(∀ j,0≤publicManyRow s (a b) (w b) (label b) n j v)∧
          (∑ j,publicManyRow s (a b) (w b) (label b) n j v)≤biasedOrbitMass (publicManyWeights s (a b) (w b) n) v)∧
        (∀ b j,(n:ℝ)^s*(∑ v,publicManyRow s (a b) (w b) (label b) n j v)=persuasionRareMass (w b) (label b) j))∧
      (∀ b j,0<persuasionRareMass (w b) (label b) j →
        Tendsto (fun n:ℕ=>
          (∑ v,publicManyRow s (a b) (w b) (label b) n j v*centeredFraction p
            (biasedOrbitFact (publicManyFacts p s (x b) (t b) n) v))/
          (∑ v,publicManyRow s (a b) (w b) (label b) n j v)) atTop
            (𝓝 (persuasionRareMean (w b) (t b) (label b) j))):=by
  obtain ⟨x,a,A⟩:=public_many_realization p hp hp1 s hs odd d w t wn hl hu bal cap pool slice
  refine ⟨x,a,?_,?_⟩
  · filter_upwards [A] with n H
    obtain ⟨hn,C,N,S,M⟩:=H
    refine ⟨N,S,M,fun b v=>public_many_row_partition s n (a b) (w b) (label b) v (N b v),?_⟩
    intro b j
    simpa [persuasionRareMass] using public_many_scaled_row_exact p s n (x b) (a b) (w b) (t b) (label b) j (fun _=>1) hn (C b)
  · intro b j hj
    let mass:=persuasionRareMass (w b) (label b) j
    have C:Tendsto (fun n:ℕ=>(∑ i,w b i*(if label b i=some j then 1 else 0)*
      (biasedGridNode p n ((n:ℝ)*t b i)/(n:ℝ)))) atTop
      (𝓝 (∑ i,w b i*(if label b i=some j then 1 else 0)*t b i)):=by
      apply tendsto_finset_sum
      intro i _
      exact (biased_macro_normalized_limit p (t b i) (hl b i) (hu b i)).const_mul _
    have Q:=C.div_const mass
    apply Q.congr'
    filter_upwards [A] with n H
    have B:=public_many_scaled_row_exact p s n (x b) (a b) (w b) (t b) (label b) j (fun x=>x) H.1 (H.2.1 b)
    have E:=public_many_scaled_row_exact p s n (x b) (a b) (w b) (t b) (label b) j (fun _=>1) H.1 (H.2.1 b)
    simp only [mul_one] at E
    have N:0<(n:ℝ):=by exact_mod_cast H.1
    change (∑ i,w b i*(if label b i=some j then 1 else 0)*
      (biasedGridNode p n ((n:ℝ)*t b i)/(n:ℝ)))/mass=_
    rw [←B]
    change (n:ℝ)^s*_ / mass=_
    rw [show mass=(n:ℝ)^s*(∑ v,publicManyRow s (a b) (w b) (label b) n j v) from E.symm]
    rw [mul_div_mul_left _ _ (pow_ne_zero _ N.ne')]
#print axioms public_many_signal_realization
end
end DecisionDispatch
