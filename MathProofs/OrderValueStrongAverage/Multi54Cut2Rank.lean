import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi54Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 5→List ℚ:=![[(0:ℚ), (134254963/9983610:ℚ), (541831/104622:ℚ), (17825396/13339305:ℚ), (18953/113526:ℚ), (1067/63070:ℚ), (517/567630:ℚ), (11/567630:ℚ)], [(0:ℚ), (4527396949/4908864240:ℚ)], [(0:ℚ), (2805911899/3038820720:ℚ)], [(0:ℚ), (1209774242/1329484065:ℚ)], [(0:ℚ), (4843423469/864723249:ℚ), (11464052287/3362812635:ℚ), (123102658597/60530627430:ℚ), (35920999451/30265313715:ℚ), (21672935/32026787:ℚ), (11413214768/30265313715:ℚ), (6233965646/30265313715:ℚ), (53044162/480401805:ℚ), (350226127/6053062743:ℚ), (991636556/30265313715:ℚ), (59008562/3362812635:ℚ), (2228621/258677895:ℚ), (166315/51735579:ℚ)]]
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
  · change t<14 at ht
    change mass 4 t = rankMass ext entries 4 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 4 t ht]
    have H:∀ v:Fin 14,mass 4 v.val=sliceMass ext entries 4 v.val:=by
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
end Multi54Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
