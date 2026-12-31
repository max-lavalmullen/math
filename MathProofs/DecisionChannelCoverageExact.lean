import MathProofs.DecisionChannelCoverageGroup
namespace DecisionChannelCoverage
open Finset
noncomputable section
variable {G Z : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Exact shared-seed Hamming success with the additive uniform-noise experiment.
The rank of a codebook is the size of its union of translates of the noise support. -/
theorem group_exact_coverage (S : Finset G) (SN : S.Nonempty) :
    ∃ c : ℕ, (∀ d : Z→G,coverCount (groupSupport S) d≤c) ∧
      (∃ d : Z→G,coverCount (groupSupport S) d=c) ∧
      (∀ (U : Type) [Fintype U] (π : U→ℝ) (E : U→G→Z→ℝ) (D : U→Z→G→ℝ),
        (∀ u,0≤π u)→(∑ u,π u=1)→(∀ u x z,0≤E u x z)→(∀ u x,∑ z,E u x z=1)→
        (∀ u z k,0≤D u z k)→(∀ u z,∑ k,D u z k=1)→
        ∃ k,normalizedGain S π E D k≤(c:ℝ)/(Fintype.card G*S.card)) ∧
      (∃ (π : G→ℝ) (E : G→G→Z→ℝ) (D : G→Z→G→ℝ),
        (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
        (∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)∧
        ∀ k,normalizedGain S π E D k=(c:ℝ)/(Fintype.card G*S.card)) := by
  classical
  obtain ⟨d,_,H⟩:=exists_max_image (univ : Finset (Z→G)) (coverCount (groupSupport S)) univ_nonempty
  have C (d' : Z→G) : coverCount (groupSupport S) d'≤coverCount (groupSupport S) d := H d' (mem_univ _)
  refine ⟨_,C,⟨d,rfl⟩,?_,group_shared_achieve S SN d⟩
  intro U I π E D PN PS EN ES DN DS
  exact group_shared_upper S SN π E D PN PS EN ES DN DS _ C

#print axioms group_exact_coverage
end
end DecisionChannelCoverage
