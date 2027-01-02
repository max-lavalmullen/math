import MathProofs.DecisionDispatchPublicBitAssembly
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I:Type} [Fintype I]
/-- Rearrange the two finite sums: drawing the public bit and then a uniform
permutation is the same law as permuting the pooled count distribution. -/
theorem public_bit_pooled_orbit (p:ℝ) (n k:ℕ) {Ω:Type} [Fintype Ω]
    (μ:Bool→Ω→ℝ) (F:Bool→Ω→Fin n→Bool)
    (P:biasedMarginal p
      (biasedOrbitMass (J:=Fin n) (publicBitMass p μ))
      (biasedOrbitFact (fun v:Bool×Ω=>F v.1 v.2)) k):
    biasedMarginal p (publicBitMass p (fun b=>biasedOrbitMass (J:=Fin n) (μ b)))
      (fun v:Bool×(Ω×Equiv.Perm (Fin n))=>biasedOrbitFact (F v.1) v.2) k:=by
  intro S hs y
  rw [←P S hs y]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro σ _
  have E:biasedOrbitFact (F b) (i,σ)=biasedOrbitFact (fun v:Bool×Ω=>F v.1 v.2) ((b,i),σ):=rfl
  rw [E]
  simp only [publicBitMass,biasedOrbitMass]
  ring
/-- Exact joint limited independence with positive central weights and
prescribed branch-specific macroscopic tail weights. -/
theorem public_bit_realization (p:ℝ) (hp:0<p) (hp1:p<1) (s:ℕ) (hs:0<s)
    (odd:Bool) (w t:Bool→I→ℝ)
    (wn:∀ b i,0≤w b i) (hl:∀ b i,-p≤t b i) (hu:∀ b i,t b i≤1-p)
    (bal:odd=true→∑ b:Bool,bernProb p b*(∑ i,w b i*(t b i)^(2*s+1))=0)
    (pos:∀ b,0<publicBitDepletion p s odd w t b)
    (cap:∀ b,publicBitDepletion p s odd w t b<(s.factorial:ℝ)*(p*(1-p))^s):
    ∃ a:Bool→ℕ→SignedCenter s→ℝ,∀ᶠ n:ℕ in atTop,
      0<n∧(∀ b i,biasedSignedCounts p s (t b) n i≤n)∧
      (∀ (b:Bool) (v:(SignedCenter s⊕I)×Equiv.Perm (Fin n)),0≤biasedOrbitMass (biasedSignedWeights s (a b) (w b) n) v)∧
      (∀ b,∑ v:(SignedCenter s⊕I)×Equiv.Perm (Fin n),biasedOrbitMass (biasedSignedWeights s (a b) (w b) n) v=1)∧
      biasedMarginal p
        (publicBitMass p (fun b=>biasedOrbitMass (J:=Fin n) (biasedSignedWeights s (a b) (w b) n)))
        (publicBitFact (fun b=>biasedOrbitFact (biasedSignedFacts p s (t b) n))) (publicBitOrder s odd):=by
  obtain ⟨a,A⟩:=public_bit_exact_count_laws p hp hp1 s hs odd w t wn hl hu bal pos cap
  refine ⟨a,?_⟩
  filter_upwards [A] with n H
  let μ(b:Bool):=biasedSignedWeights s (a b) (w b) n
  let F(b:Bool):=biasedSignedFacts p s (t b) n
  have B(b:Bool):=biased_orbit_marginal_of_power_match p n (publicBitOrder s odd-1)
    (μ b) (F b) (biased_unnormalize_moments p n _ H.1 _ _ (H.2.2.2.1 b))
  have M(j:ℕ)(hj:j≤publicBitOrder s odd):
      (∑ v:Bool×(SignedCenter s⊕I),publicBitMass p μ v*
        (centeredSum p (F v.1 v.2)/Real.sqrt (n:ℝ))^j)=publicBitIIDMoment p j n:=by
    rw [←H.2.2.2.2 j hj,Fintype.sum_prod_type]
    apply sum_congr rfl;intro b _
    unfold publicBitCountMoment
    rw [mul_sum]
    apply sum_congr rfl;intro i _
    unfold publicBitMass μ F
    ring
  have P:=biased_orbit_marginal_of_power_match p n (publicBitOrder s odd)
    (publicBitMass p μ) (fun v=>F v.1 v.2)
    (biased_unnormalize_moments p n _ H.1 _ _ M)
  refine ⟨H.1,H.2.2.1,fun b v=>biased_orbit_mass_nonneg (μ b) (H.2.1 b) v,fun b=>(B b).1,?_⟩
  exact public_bit_marginal_assembly p _ _ _ (fun b=>(B b).2)
    (public_bit_pooled_orbit p n _ μ F P.2)
#print axioms public_bit_pooled_orbit
#print axioms public_bit_realization
end
end DecisionDispatch
