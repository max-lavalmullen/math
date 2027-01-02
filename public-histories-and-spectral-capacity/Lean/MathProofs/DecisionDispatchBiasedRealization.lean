import MathProofs.DecisionDispatchBiasedAssembly
import MathProofs.DecisionDispatchBiasedOrbitConverse
import MathProofs.DecisionDispatchBiasedPayoff
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
/-- Strict interior of the signed macroscopic tail region is realized by
genuine (2s+1)-wise independent Bernoulli facts. In the same sequence of
laws every continuous localized payoff attains its prescribed limit. -/
theorem biased_odd_operational_realization (p:ℝ) (hp:0<p) (hp1:p<1)
    (s:ℕ) (hs:0<s) (w t:I→ℝ) (wn:∀ i,0≤w i) (hl:∀ i,-p≤t i) (hu:∀ i,t i≤1-p)
    (balance:∑ i,w i*(t i)^(2*s+1)=0)
    (hb:0<∑ i,w i*(t i)^(2*s))
    (hb1:∑ i,w i*(t i)^(2*s)<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:ℕ→SignedCenter s→ℝ,
      (∀ᶠ n:ℕ in atTop,
        (∀ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),0≤biasedOrbitMass (biasedSignedWeights s a w n) v)∧
        (∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),biasedOrbitMass (biasedSignedWeights s a w n) v=1)∧
        biasedMarginal p (biasedOrbitMass (J:=Fin n) (biasedSignedWeights s a w n))
          (biasedOrbitFact (biasedSignedFacts p s t n)) (2*s+1)) ∧
      (∀ (f:ℝ→ℝ) (c:ℝ),Continuous f→0<c→(∀ u,|u|<c→f u=0)→
        Tendsto (fun n:ℕ=>(n:ℝ)^s*(∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),
          biasedOrbitMass (biasedSignedWeights s a w n) v*
          f (centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v))))
          atTop (𝓝 (∑ i,w i*f (t i)))):=by
  obtain ⟨a,A⟩:=biased_signed_assembly p hp hp1 s hs w t wn hl hu balance hb hb1
  refine ⟨a,?_,?_⟩
  · filter_upwards [A] with n H
    exact ⟨biased_orbit_mass_nonneg _ H.1,biased_orbit_marginal_of_power_match p n _ _ _ H.2.2⟩
  · intro f c hf hc zero
    have T:=biased_grid_payoff_limit p hp hp1 s (signedSpecNode s (p*(1-p))) a w t hl hu f hf c hc zero
    apply T.congr'
    filter_upwards [A] with n H
    have E: (∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),
        biasedOrbitMass (biasedSignedWeights s a w n) v*
        f (centeredFraction p (biasedOrbitFact (biasedSignedFacts p s t n) v)))=
      ∑ i:SignedCenter s⊕I,biasedSignedWeights s a w n i*f (centeredFraction p (biasedSignedFacts p s t n i)):=by
      simpa [centeredFraction] using biased_orbit_payoff p (biasedSignedWeights s a w n)
        (biasedSignedFacts p s t n) (fun v=>f (v/(n:ℝ)))
    rw [E]
    have E2 (i:SignedCenter s⊕I) : centeredFraction p (biasedSignedFacts p s t n i) =
        (((biasedSignedCounts p s t n i:ℕ):ℝ)-(n:ℝ)*p)/(n:ℝ) := by
      unfold centeredFraction biasedSignedFacts
      rw [Fintype.card_fin,biased_count_fact_sum p n _ (H.2.1 i)]
    simp_rw [E2]
    simp only [Fintype.sum_sum_type,biasedSignedWeights,biasedSignedCounts,Sum.elim_inl,Sum.elim_inr,biasedGridNode,biasedMacroNode]
    <;> rfl
#print axioms biased_odd_operational_realization
end
end DecisionDispatch
