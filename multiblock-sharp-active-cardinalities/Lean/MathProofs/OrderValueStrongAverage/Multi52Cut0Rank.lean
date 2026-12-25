import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi52Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 4→List ℚ:=![[(0:ℚ), (126727507/9837100:ℚ), (8198369/1513400:ℚ), (56559/37835:ℚ), (41283/216200:ℚ), (52239/2572780:ℚ), (5907/5145560:ℚ), (33/1286390:ℚ)], [(0:ℚ), (86549777/95560400:ℚ)], [(0:ℚ), (5245556697/5752736080:ℚ)], [(0:ℚ), (1016173/183911:ℚ), (172745712/51363715:ℚ), (42243297/21149765:ℚ), (24382866/21149765:ℚ), (13629002/21149765:ℚ), (7368638/21149765:ℚ), (3878162/21149765:ℚ), (2029942/21149765:ℚ), (160022/3021395:ℚ), (24273/919555:ℚ), (16182/1626905:ℚ)]]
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
end Multi52Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
