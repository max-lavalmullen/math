import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi54Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 5→List ℚ:=![[(0:ℚ), (134254963/9983610:ℚ), (541831/104622:ℚ), (17825396/13339305:ℚ), (18953/113526:ℚ), (1067/63070:ℚ), (517/567630:ℚ), (11/567630:ℚ)], [(0:ℚ), (4527396949/4908864240:ℚ)], [(0:ℚ), (1643737981/1823292432:ℚ)], [(0:ℚ), (1209774242/1329484065:ℚ)], [(0:ℚ), (33864481102/6053062743:ℚ), (3814409883/1120937545:ℚ), (17535410777/8647232490:ℚ), (340510667/288241083:ℚ), (6774518774/10088437905:ℚ), (489819986/1315883205:ℚ), (1879933/9332505:ℚ), (1071483814/10088437905:ℚ), (1633812034/30265313715:ℚ), (14036986/480401805:ℚ), (99789/6962345:ℚ), (66526/12317995:ℚ)]]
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
  · change t<13 at ht
    change mass 4 t = rankMass ext entries 4 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 4 t ht]
    have H:∀ v:Fin 13,mass 4 v.val=sliceMass ext entries 4 v.val:=by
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
end Multi54Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
