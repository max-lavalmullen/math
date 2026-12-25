import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi51Cut5Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut5
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 5→List ℚ:=![[(0:ℚ), (49467106/3972675:ℚ), (1257464/264845:ℚ), (538967/567525:ℚ), (122408/794535:ℚ), (335192/22511825:ℚ), (50908/67535475:ℚ), (143/9647925:ℚ)], [(0:ℚ), (2931059/3178140:ℚ)], [(0:ℚ), (1507518473/1659443100:ℚ)], [(0:ℚ), (1100192008/1244582325:ℚ)], [(0:ℚ), (54847383139/10205575065:ℚ), (1946167252/600327945:ℚ), (382056586/200109315:ℚ), (131282180/120065589:ℚ), (1819468306/3001639725:ℚ), (1508212/4653705:ℚ), (100613383/600327945:ℚ), (1148922/13340621:ℚ), (446803/9529015:ℚ), (1542684/66703105:ℚ), (116870/13340621:ℚ)]]
def mass(j:Fin 5)(t:ℕ):ℚ:=(masses j).getD t 0
theorem mass_ok:∀ j t,t<ext j→mass j t=rankMass ext entries j t:=by
  intro j t ht
  fin_cases j
  · change t<8 at ht
    change mass 0 t = rankMass ext entries 0 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 0 t ht]
    have H:∀ v:Fin 8,mass 0 v.val=sliceMass ext entries 0 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 1 t = rankMass ext entries 1 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 1 t ht]
    have H:∀ v:Fin 2,mass 1 v.val=sliceMass ext entries 1 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 2 t = rankMass ext entries 2 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 2 t ht]
    have H:∀ v:Fin 2,mass 2 v.val=sliceMass ext entries 2 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 3 t = rankMass ext entries 3 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 3 t ht]
    have H:∀ v:Fin 2,mass 3 v.val=sliceMass ext entries 3 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<12 at ht
    change mass 4 t = rankMass ext entries 4 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 4 t ht]
    have H:∀ v:Fin 12,mass 4 v.val=sliceMass ext entries 4 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
theorem yq:∀ i,q i=fastY A sizes β i:=by
  intro i
  change q i=fastY A sizes (mixedBeta ext entries) i
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok i]
  fin_cases i <;> decide +kernel

#print axioms yq

end
end Multi51Cut5
end StrongAverage
end HeterogeneousSure
end OrderValue
