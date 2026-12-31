import MathProofs.DecisionChannelCoverageExact
namespace DecisionChannelCoverage
open Finset
noncomputable section
variable {G Z : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

theorem group_cover_full_iff (S : Finset G) (d : Z→G) :
    coverCount (groupSupport S) d=Fintype.card G ↔ ∀ x : G,bookCovers (groupSupport S) d x := by
  classical
  unfold coverCount
  constructor
  · intro H x
    have J : (univ.filter (fun x=>bookCovers (groupSupport S) d x))=univ := eq_univ_of_card _ H
    have hx : x∈(univ.filter (fun x=>bookCovers (groupSupport S) d x)) := by rw [J];simp
    exact (mem_filter.mp hx).2
  · intro H
    simp [H]

theorem group_saturation_requires_cover {U : Type} [Fintype U] (S : Finset G) (SN : S.Nonempty)
    (π : U→ℝ) (E : U→G→Z→ℝ) (D : U→Z→G→ℝ)
    (PN : ∀ u,0≤π u) (PS : ∑ u,π u=1)
    (EN : ∀ u x z,0≤E u x z) (ES : ∀ u x,∑ z,E u x z=1)
    (DN : ∀ u z k,0≤D u z k) (DS : ∀ u z,∑ k,D u z k=1)
    (H : ∀ k,1/(S.card:ℝ)≤normalizedGain S π E D k) :
    ∃ d : Z→G,∀ x : G,bookCovers (groupSupport S) d x := by
  obtain ⟨c,C,⟨d,HD⟩,V,_⟩:=group_exact_coverage (Z:=Z) S SN
  obtain ⟨k,K⟩:=V U π E D PN PS EN ES DN DS
  have P : (0:ℝ)<(Fintype.card G:ℝ)*(S.card:ℝ) := mul_pos
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast card_pos.mpr SN)
  have T : (1/(S.card:ℝ))*((Fintype.card G:ℝ)*(S.card:ℝ))≤c := (le_div_iff₀ P).mp ((H k).trans K)
  have SP : (S.card:ℝ)≠0 := by exact_mod_cast (ne_of_gt (card_pos.mpr SN))
  have E' : (1/(S.card:ℝ))*((Fintype.card G:ℝ)*(S.card:ℝ))=Fintype.card G := by field_simp
  rw [E'] at T
  have D' : coverCount (groupSupport S) d≤Fintype.card G := by unfold coverCount;exact card_le_univ _
  have J : Fintype.card G≤c := by exact_mod_cast T
  exact ⟨d,(group_cover_full_iff S d).mp (by omega)⟩

theorem group_saturation_achieved (S : Finset G) (SN : S.Nonempty) (d : Z→G)
    (H : ∀ x : G,bookCovers (groupSupport S) d x) :
    ∃ (π : G→ℝ) (E : G→G→Z→ℝ) (D : G→Z→G→ℝ),
      (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
      (∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k,normalizedGain S π E D k=1/(S.card:ℝ) := by
  obtain ⟨π,E,D,PN,PS,EN,ES,DN,DS,K⟩:=group_shared_achieve S SN d
  have C:= (group_cover_full_iff S d).mpr H
  have GP : (Fintype.card G:ℝ)≠0 := by exact_mod_cast (ne_of_gt Fintype.card_pos)
  refine ⟨π,E,D,PN,PS,EN,ES,DN,DS,fun k=>?_⟩
  rw [K,C]
  field_simp

#print axioms group_cover_full_iff
#print axioms group_saturation_requires_cover
#print axioms group_saturation_achieved
end
end DecisionChannelCoverage
