import MathProofs.DecisionDispatchBiasedWeightedLower
import MathProofs.DecisionDispatchBiasedRealization
import MathProofs.DecisionDispatchBiasedEvenRealization
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
/-- Every nontrivial strict interior weighted law is approached by true
biased independent marginals, simultaneously for all continuous localized
normalized payoff profiles. Atoms at zero may be discarded. -/
theorem biased_weighted_operational_realization (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (w t:I → ℝ) (wn:∀ i,0 ≤ w i) (hl:∀ i,-p ≤ t i) (hu:∀ i,t i ≤ 1-p)
    (bal:odd=true  →  ∑ i,w i*t i=0)
    (pos:0<∑ i,w i*(if t i=0 then 0 else 1))
    (bud:∑ i,w i<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ → SignedCenter s → ℝ,
      (∀ᶠ n:ℕ in atTop,
        (∀ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),0 ≤ biasedOrbitMass (biasedSignedWeights s a (biasedRawWeight s w t) n) v)∧
        (∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),biasedOrbitMass (biasedSignedWeights s a (biasedRawWeight s w t) n) v=1)∧
        biasedMarginal p (biasedOrbitMass (J:=Fin n) (biasedSignedWeights s a (biasedRawWeight s w t) n))
          (biasedOrbitFact (biasedSignedFacts p s t n)) (2*s+(if odd then 1 else 0)))∧
      (∀ (g:ℝ → ℝ) (c:ℝ),Continuous g  →  0<c  →  (∀ u,|u|<c  →  g u=0)  → 
        Tendsto (fun n:ℕ=>(n:ℝ)^s*(∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),
          biasedOrbitMass (biasedSignedWeights s a (biasedRawWeight s w t) n) v*
          ((centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v))^(2*s)*
          g (centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v)))))
        atTop (𝓝 (∑ i,w i*g (t i)))):=by
  let z:=biasedRawWeight s w t
  obtain ⟨zn,eq,balEq,payEq⟩:=biased_raw_weight_conversion s hs w t wn
  have P:0<∑ i,z i*(t i)^(2*s):=by simpa [z,eq] using pos
  have B:∑ i,z i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s:=
    lt_of_le_of_lt (biased_raw_budget_le s hs w t wn) bud
  cases h:odd with
  | false=>
    obtain ⟨a,A,T⟩:=biased_even_operational_realization p hp hp1 s hs z t zn hl hu P B
    refine ⟨a,by simpa [h,z] using A,?_⟩
    intro g c hg hc gz
    have f0:∀ u,|u|<c  →  u^(2*s)*g u=0:=fun u hu=>by rw [gz u hu,mul_zero]
    have X:=T (fun u=>u^(2*s)*g u) c (by fun_prop) hc f0
    have g0:g 0=0:=gz 0 (by simpa using hc)
    simpa [z,payEq g g0] using X
  | true=>
    have H:∑ i,z i*(t i)^(2*s+1)=0:=by rw [show z=biasedRawWeight s w t from rfl,balEq];exact bal h
    obtain ⟨a,A,T⟩:=biased_odd_operational_realization p hp hp1 s hs z t zn hl hu H P B
    refine ⟨a,by simpa [h,z] using A,?_⟩
    intro g c hg hc gz
    have f0:∀ u,|u|<c  →  u^(2*s)*g u=0:=fun u hu=>by rw [gz u hu,mul_zero]
    have X:=T (fun u=>u^(2*s)*g u) c (by fun_prop) hc f0
    have g0:g 0=0:=gz 0 (by simpa using hc)
    simpa [z,payEq g g0] using X
#print axioms biased_weighted_operational_realization
end
end DecisionDispatch
