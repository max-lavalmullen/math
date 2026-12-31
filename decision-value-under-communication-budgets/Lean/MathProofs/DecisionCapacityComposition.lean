import MathProofs.DecisionChannelCoverageSaturation
import MathProofs.DecisionChannelCoverageCyclic
namespace DecisionChannelCoverage
open Finset
noncomputable section

theorem cyclic_saturation_needs_five {M:ℕ} [Nonempty (Fin M)]
    {U:Type} [Fintype U] (π : U→ℝ) (E : U→ZMod 12→Fin M→ℝ) (D : U→Fin M→ZMod 12→ℝ)
    (PN : ∀ u,0≤π u) (PS : ∑ u,π u=1)
    (EN : ∀ u x z,0≤E u x z) (ES : ∀ u x,∑ z,E u x z=1)
    (DN : ∀ u z k,0≤D u z k) (DS : ∀ u z,∑ k,D u z k=1)
    (H : ∀ k,1/3≤normalizedGain cyclicNoise π E D k) : 5≤M := by
  have SN : cyclicNoise.Nonempty := ⟨0,by decide⟩
  have V (k:ZMod 12) : 1/(cyclicNoise.card:ℝ)≤normalizedGain cyclicNoise π E D k:=by simpa only [cyclic_noise_card,Nat.cast_ofNat] using H k
  obtain ⟨d,C⟩:=group_saturation_requires_cover cyclicNoise SN π E D PN PS EN ES DN DS V
  have F := (group_cover_full_iff cyclicNoise d).mpr C
  rw [cyclic_count_image,ZMod.card] at F
  by_contra! h
  have T : (univ.image d).card≤M := by simpa using card_image_le (s:=univ) (f:=d)
  have J := cyclic_four_upper (univ.image d) (by omega)
  omega

def productSupport : Finset (ZMod 12 × ZMod 12) := cyclicNoise ×ˢ cyclicNoise

def productBook : Fin 24→ZMod 12 × ZMod 12 :=
  ![(0,2),(0,9),(1,0),(1,7),(2,4),(2,9),(2,11),(3,1),(3,5),(4,8),(5,3),(5,10),
    (6,0),(6,6),(7,1),(7,5),(7,9),(8,7),(8,11),(9,4),(10,3),(10,8),(11,5),(11,10)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem product_book_covers_row (a:ZMod 12) :
    ∀ b:ZMod 12,∃ z:Fin 24,(a,b)-productBook z∈productSupport := by
  fin_cases a <;> decide

theorem product_book_covers : ∀ x,bookCovers (groupSupport productSupport) productBook x := by
  rintro ⟨a,b⟩
  exact product_book_covers_row a b

theorem productSupport_card : productSupport.card=9 := by
  rw [productSupport,card_product,cyclic_noise_card]

theorem product_twentyfour_saturates :
    ∃ (π:(ZMod 12 × ZMod 12)→ℝ)
      (E:(ZMod 12 × ZMod 12)→(ZMod 12 × ZMod 12)→Fin 24→ℝ)
      (D:(ZMod 12 × ZMod 12)→Fin 24→(ZMod 12 × ZMod 12)→ℝ),
      (∀ u,0≤π u)∧(∑ u,π u=1)∧(∀ u x z,0≤E u x z)∧(∀ u x,∑ z,E u x z=1)∧
      (∀ u z k,0≤D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k,normalizedGain productSupport π E D k=1/9 := by
  have SN : productSupport.Nonempty:=⟨(0,0),by decide⟩
  obtain ⟨π,E,D,PN,PS,EN,ES,DN,DS,H⟩:=group_saturation_achieved productSupport SN productBook product_book_covers
  exact ⟨π,E,D,PN,PS,EN,ES,DN,DS,fun k=>by simpa only [productSupport_card,Nat.cast_ofNat] using H k⟩

#print axioms cyclic_saturation_needs_five
#print axioms product_book_covers
#print axioms productSupport_card
#print axioms product_twentyfour_saturates
end
end DecisionChannelCoverage
