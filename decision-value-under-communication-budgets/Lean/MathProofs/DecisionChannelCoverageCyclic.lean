import MathProofs.DecisionChannelCoverageGroup
namespace DecisionChannelCoverage
open Finset
noncomputable section

def cyclicNoise : Finset (ZMod 12) := {0,1,3}
def cyclicUnion (B : Finset (ZMod 12)) : Finset (ZMod 12) :=
  B.biUnion (fun j=>cyclicNoise.image (fun s=>s+j))

theorem cyclic_noise_card : cyclicNoise.card=3 := by decide

theorem cyclic_count_image {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] (d : Z→ZMod 12) :
    coverCount (groupSupport cyclicNoise) d=(cyclicUnion (univ.image d)).card := by
  classical
  unfold coverCount
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and,bookCovers,groupSupport,cyclicUnion,mem_biUnion,mem_image]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨d z,⟨z,rfl⟩,x-d z,hz,sub_add_cancel x (d z)⟩
  · rintro ⟨j,⟨z,rfl⟩,s,hs,h⟩
    exact ⟨z,by rwa [←h,add_sub_cancel_right]⟩

theorem cyclic_union_le (B : Finset (ZMod 12)) :
    (cyclicUnion B).card≤3*B.card := by
  unfold cyclicUnion
  calc
    _ ≤ ∑ j∈B,(cyclicNoise.image (fun s=>s+j)).card := card_biUnion_le
    _ ≤ ∑ _j∈B,cyclicNoise.card := sum_le_sum fun _ _=>card_image_le
    _ = _ := by simp [cyclic_noise_card,mul_comm]

theorem cyclic_union_shift (B : Finset (ZMod 12)) (a : ZMod 12) :
    cyclicUnion (B.image (fun x=>x+a))=(cyclicUnion B).image (fun x=>x+a) := by
  ext x
  simp only [cyclicUnion,mem_biUnion,mem_image]
  constructor
  · rintro ⟨j,⟨k,hk,rfl⟩,v,hv,h⟩
    exact ⟨v+k,⟨k,hk,v,hv,rfl⟩,by rw [←h,add_assoc]⟩
  · rintro ⟨j,⟨k,hk,v,hv,rfl⟩,h⟩
    exact ⟨k+a,⟨k,hk,rfl⟩,v,hv,by rw [←h,add_assoc]⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem cyclic_four_zero (a b : ZMod 12) :
    ∀ c : ZMod 12,(cyclicUnion ({0,a,b,c}:Finset (ZMod 12))).card≤10 := by
  fin_cases a <;> fin_cases b <;> decide

theorem cyclic_four_upper (B : Finset (ZMod 12)) (H : B.card≤4) : (cyclicUnion B).card≤10 := by
  by_cases h : B.card≤3
  · exact (cyclic_union_le B).trans (by omega)
  · have H4 : B.card=4 := by omega
    obtain ⟨a,b,c,d,_,_,_,_,_,_,rfl⟩:=card_eq_four.mp H4
    have E : ({a,b,c,d}:Finset (ZMod 12))=({0,b-a,c-a,d-a}:Finset (ZMod 12)).image (fun x=>x+a) := by
      simp
    rw [E,cyclic_union_shift,card_image_of_injective]
    · exact cyclic_four_zero (b-a) (c-a) (d-a)
    · exact fun x y h=>add_right_cancel h

theorem cyclic_three_witness : (cyclicUnion ({0,4,8}:Finset (ZMod 12))).card=9 := by decide
theorem cyclic_four_witness : (cyclicUnion ({5,6,10,11}:Finset (ZMod 12))).card=10 := by decide
theorem cyclic_five_witness : (cyclicUnion ({3,5,6,10,11}:Finset (ZMod 12))).card=12 := by decide

#print axioms cyclic_count_image
#print axioms cyclic_union_le
#print axioms cyclic_four_upper
#print axioms cyclic_three_witness
#print axioms cyclic_four_witness
#print axioms cyclic_five_witness
end
end DecisionChannelCoverage
