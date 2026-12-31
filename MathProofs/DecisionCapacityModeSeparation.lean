import MathProofs.DecisionCapacityPositiveCyclic
namespace DecisionCapacity
open Finset DecisionChannelCoverage
noncomputable section

theorem full_mode_exact {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ν : G→ℝ) (r : ℝ) (B : ∀ y,ν y≤r) (H : ∃ y,ν y=r) :
    ExactPass (Z:=G) (hammingWeighted ν) r := by
  obtain ⟨s,hs⟩:=H
  refine ⟨(weighted_mode_capacity_saturation ν r B).2 ⟨id,?_⟩,fun w EX=>?_⟩
  · intro x
    exact ⟨x-s,by simp [hs]⟩
  · obtain ⟨d,hd⟩:=(invariant_capacity_iff_uniform (hammingWeighted ν) (hammingWeighted_invariant ν) w).1 EX
    exact hd.trans (mode_book_saturation ν r B d).1

def cosetNoiseSupport : Finset (ZMod 12) := {0,4,8}

def alternateW (δ:ℝ) : ZMod 12→ZMod 12→ZMod 12→ℝ :=
  hammingWeighted (levelNoise cosetNoiseSupport ((1-3*δ)/12) δ)

theorem coset_book_covers : coverCount (groupSupport cosetNoiseSupport) (![0,1,2,3]:Fin 4→ZMod 12)=12 := by
  classical
  have H : ∀ x : ZMod 12,∃ j : Fin 4,x-(![0,1,2,3]:Fin 4→ZMod 12) j ∈ cosetNoiseSupport := by decide
  have T : ∀ x,bookCovers (groupSupport cosetNoiseSupport) (![0,1,2,3]:Fin 4→ZMod 12) x := H
  unfold coverCount
  simp [T,ZMod.card]

theorem alternate_four_exact (δ:ℝ) (D:0≤δ) :
    ExactPass (Z:=Fin 4) (alternateW δ) (cycValue δ 12) := by
  let d:Fin 4→ZMod 12:=![0,1,2,3]
  have C (b:Fin 4→ZMod 12) : coverCount (groupSupport cosetNoiseSupport) b≤12 := by
    unfold coverCount
    exact (card_le_univ _).trans (by rw [ZMod.card])
  unfold ExactPass alternateW cycValue
  simpa only [ZMod.card,Nat.cast_ofNat] using levelNoise_capacity_exact cosetNoiseSupport ((1-3*δ)/12) δ D 12 C d coset_book_covers

theorem same_full_value_different_capacity (δ:ℝ) (D:0 < δ) :
    ExactPass (Z:=ZMod 12) (cycW δ) (cycValue δ 12) ∧
    ExactPass (Z:=ZMod 12) (alternateW δ) (cycValue δ 12) ∧
    ExactPass (Z:=Fin 4) (cycW δ) (cycValue δ 10) ∧
    ExactPass (Z:=Fin 4) (alternateW δ) (cycValue δ 12) ∧
    cycValue δ 12>cycValue δ 10 := by
  refine ⟨?_,?_,cyc_level_four δ D.le,alternate_four_exact δ D.le,?_⟩
  · unfold cycW cycNoise cycValue
    apply full_mode_exact
    · intro y;unfold levelNoise;split <;> norm_num <;> linarith
    · refine ⟨0,?_⟩;simp [levelNoise,cyclicNoise]
  · unfold alternateW cycValue
    apply full_mode_exact
    · intro y;unfold levelNoise;split <;> norm_num <;> linarith
    · refine ⟨0,?_⟩;simp [levelNoise,cosetNoiseSupport]
  · unfold cycValue;push_cast;linarith

#print axioms full_mode_exact
#print axioms coset_book_covers
#print axioms same_full_value_different_capacity
end
end DecisionCapacity
