import MathProofs.DecisionChannelCoverageCyclic
namespace DecisionChannelCoverage
open Finset
noncomputable section

def cycExact (M : ℕ) (g : ℝ) : Prop :=
  (∀ (U : Type) [Fintype U] (π : U→ℝ) (E : U→ZMod 12→Fin M→ℝ) (D : U→Fin M→ZMod 12→ℝ),
    (∀ u,0≤π u)→(∑ u,π u=1)→(∀ u x z,0≤E u x z)→(∀ u x,∑ z,E u x z=1)→
    (∀ u z k,0≤D u z k)→(∀ u z,∑ k,D u z k=1)→∃ k,normalizedGain cyclicNoise π E D k≤g) ∧
  (∃ (π : ZMod 12→ℝ) (E : ZMod 12→ZMod 12→Fin M→ℝ) (D : ZMod 12→Fin M→ZMod 12→ℝ),
    (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
    (∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)∧∀ k,normalizedGain cyclicNoise π E D k=g)

theorem cyc_exact_from_book {m c : ℕ} (C : ∀ d : Fin (m+1)→ZMod 12,coverCount (groupSupport cyclicNoise) d≤c)
    (d : Fin (m+1)→ZMod 12) (H : coverCount (groupSupport cyclicNoise) d=c) :
    cycExact (m+1) ((c:ℝ)/36) := by
  have SN : cyclicNoise.Nonempty := ⟨0,by decide⟩
  have K : (Fintype.card (ZMod 12):ℝ)*(cyclicNoise.card:ℝ)=36 := by rw [ZMod.card,cyclic_noise_card];norm_num
  constructor
  · intro U I π E D PN PS EN ES DN DS
    obtain ⟨k,V⟩:=group_shared_upper cyclicNoise SN π E D PN PS EN ES DN DS c C
    exact ⟨k,by simpa only [Nat.cast_mul,K] using V⟩
  · obtain ⟨π,E,D,PN,PS,EN,ES,DN,DS,V⟩:=group_shared_achieve cyclicNoise SN d
    refine ⟨π,E,D,PN,PS,EN,ES,DN,DS,fun k=>?_⟩
    rw [V,H]
    simp only [Nat.cast_mul,K]

theorem cyc_three_exact : cycExact 3 (9/36) := by
  let d : Fin 3→ZMod 12 := ![0,4,8]
  have C (d' : Fin 3→ZMod 12) : coverCount (groupSupport cyclicNoise) d'≤9 := by
    rw [cyclic_count_image]
    exact (cyclic_union_le _).trans (by have H:=card_image_le (s:=univ) (f:=d');simp at H;omega)
  have H : coverCount (groupSupport cyclicNoise) d=9 := by rw [cyclic_count_image];decide
  exact cyc_exact_from_book C d H

theorem cyc_four_exact : cycExact 4 (10/36) := by
  let d : Fin 4→ZMod 12 := ![5,6,10,11]
  have C (d' : Fin 4→ZMod 12) : coverCount (groupSupport cyclicNoise) d'≤10 := by
    rw [cyclic_count_image]
    apply cyclic_four_upper
    have H:=card_image_le (s:=univ) (f:=d')
    simpa using H
  have H : coverCount (groupSupport cyclicNoise) d=10 := by rw [cyclic_count_image];decide
  exact cyc_exact_from_book C d H

theorem cyc_five_exact : cycExact 5 (12/36) := by
  let d : Fin 5→ZMod 12 := ![3,5,6,10,11]
  have C (d' : Fin 5→ZMod 12) : coverCount (groupSupport cyclicNoise) d'≤12 := by
    rw [cyclic_count_image]
    exact (card_le_univ _).trans (by rw [ZMod.card])
  have H : coverCount (groupSupport cyclicNoise) d=12 := by rw [cyclic_count_image];decide
  exact cyc_exact_from_book C d H

theorem cyclic_capacity_nonconcave :
    cycExact 3 (9/36) ∧ cycExact 4 (10/36) ∧ cycExact 5 (12/36) ∧
    (10/36:ℝ) < ((9/36:ℝ)+(12/36:ℝ))/2 := by
  exact ⟨cyc_three_exact,cyc_four_exact,cyc_five_exact,by norm_num⟩

#print axioms cyc_exact_from_book
#print axioms cyclic_capacity_nonconcave
end
end DecisionChannelCoverage
