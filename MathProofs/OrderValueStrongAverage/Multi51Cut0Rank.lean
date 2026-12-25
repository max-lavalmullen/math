import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi51Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 4→List ℚ:=![[(0:ℚ), (14181367/1135050:ℚ), (3871647/756700:ℚ), (27989/24675:ℚ), (464321/2270100:ℚ), (8437/378350:ℚ), (49907/38591700:ℚ), (286/9647925:ℚ)], [(0:ℚ), (1525858073/1659443100:ℚ)], [(0:ℚ), (1104776908/1244582325:ℚ)], [(0:ℚ), (3640752230/680371671:ℚ), (276916489/85761135:ℚ), (380819903/200109315:ℚ), (467910226/428805675:ℚ), (42289363/69805575:ℚ), (12977995/40021863:ℚ), (14378606/85761135:ℚ), (1148922/13340621:ℚ), (446803/9529015:ℚ), (1542684/66703105:ℚ), (116870/13340621:ℚ)]]
def mass(j:Fin 4)(t:ℕ):ℚ:=(masses j).getD t 0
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
  · change t<12 at ht
    change mass 3 t = rankMass ext entries 3 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 3 t ht]
    have H:∀ v:Fin 12,mass 3 v.val=sliceMass ext entries 3 v.val:=by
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
end Multi51Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
