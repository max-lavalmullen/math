import MathProofs.OrderValueStrongAverage.AggregateMultiData
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

theorem compactFlow_valid {n:ℕ}(m:ℕ)(sizes ext:Fin n→ℕ)
    (entries:List ℚ)(choice:(Fin n→ℕ)→Bool)
    (inside:∀ k∈compactGrid ext,0<∑ i,k i→
      mixedBeta ext entries k=fastChoiceWeight m sizes choice k+
        ∑ j,fastIncoming sizes (mixedBeta ext entries) j k)
    (outside:∀ k∈fastGrid sizes,k∉compactGrid ext→choice k=true):
    ∀ k∈fastGrid sizes,0<∑ i,k i→
      mixedBeta ext entries k=fastChoiceWeight m sizes choice k+
        ∑ j,fastIncoming sizes (mixedBeta ext entries) j k:=by
  intro k hk hp
  by_cases h:k∈compactGrid ext
  · exact inside k h hp
  · have H:¬∀ j,k j<ext j:=fun t=>h ((mem_compactGrid ext k).mpr t)
    have Hupdate:∀ j,¬∀ l,(Function.update k j (k j+1)) l<ext l:=by
      intro j E
      apply H
      intro l
      by_cases hl:l=j
      · subst l
        have :=E j
        simp at this
        omega
      · simpa [Function.update_of_ne hl] using E l
    have I:∀ j,fastIncoming sizes (mixedBeta ext entries) j k=0:=by
      intro j
      simp [fastIncoming,mixedBeta,Hupdate j]
    simp [mixedBeta,H,fastChoiceWeight,outside k hk h,I]

#print axioms compactFlow_valid
end
end StrongAverage
end HeterogeneousSure
end OrderValue
