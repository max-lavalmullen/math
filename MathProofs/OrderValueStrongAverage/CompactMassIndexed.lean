import MathProofs.OrderValueStrongAverage.CompactMass
import Mathlib.Data.List.GetD
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

/-- A contiguous mixed-radix block can be audited without repeatedly
normalizing all the rational entries in a product of finite grids. -/
theorem sum_getD_block (l:List ℚ)(start len:ℕ)(hl:start+len≤l.length):
    (∑ k∈Ico start (start+len),l.getD k 0)=((l.drop start).take len).sum:=by
  rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  let L:= (l.drop start).take len
  have H:L.length=len:=by simp [L,List.length_take,List.length_drop,Nat.min_eq_left (by omega :len≤l.length-start)]
  have E:(∑ k∈range len,l.getD (start+k) 0)=∑ k∈range L.length,l.getD (start+k) 0:=by rw [H]
  rw [E,←Fin.sum_univ_eq_sum_range]
  rw [←Fin.sum_univ_getElem L]
  apply Finset.sum_congr rfl
  intro i hi
  rw [List.getD_eq_getElem]
  · symm;dsimp [L];rw [List.getElem_take,List.getElem_drop]

theorem sliceMass_indexed {n:ℕ}(ext:Fin n→ℕ)(entries:List ℚ)(j:Fin n)(t start len:ℕ)
    (pos:∀ l,0<ext l)(ht:t<ext j)(tn:t≠0)
    (himage:(sliceGrid ext j t).image (mixedIndex ext)=Ico start (start+len))
    (hcard:((sliceGrid ext j t).image (mixedIndex ext)).card=(sliceGrid ext j t).card)
    (hlen:start+len≤entries.length):
    sliceMass ext entries j t=((entries.drop start).take len).sum:=by
  unfold sliceMass
  rw [if_neg tn]
  have E:(∑ k∈sliceGrid ext j t,mixedBeta ext entries k)=∑ k∈sliceGrid ext j t,entries.getD (mixedIndex ext k) 0:=by
    apply Finset.sum_congr rfl
    intro k hk
    have H:∀ l,k l<ext l:=by
      have hk':=Fintype.mem_piFinset.mp hk
      intro l
      have h:=hk' l
      by_cases e:l<j
      · simp [e] at h;rw [h];exact pos l
      · by_cases ej:l=j
        · subst l;simp at h;rw [h];exact ht
        · simpa [e,ej] using h
    simp [mixedBeta,H]
  have Q:=Finset.sum_image (f:=fun a=>entries.getD a 0) (Finset.card_image_iff.mp hcard)
  rw [E,←Q,himage]
  exact sum_getD_block entries start len hlen

#print axioms sum_getD_block
#print axioms sliceMass_indexed
end
end StrongAverage
end HeterogeneousSure
end OrderValue
