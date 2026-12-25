import MathProofs.OrderValueStrongAverage.Multi50Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi50Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 4→List ℚ:=![[(0:ℚ), (1421575649/113883350:ℚ), (15806583/3253810:ℚ), (2635867/2648450:ℚ), (175253/1059380:ℚ), (86853/5296900:ℚ), (4511/5296900:ℚ), (13/756700:ℚ)], [(0:ℚ), (211252183/227766700:ℚ)], [(0:ℚ), (113136283/130152400:ℚ)], [(0:ℚ), (145579249/26681242:ℚ), (44713009/13340621:ℚ), (6430971599/3201749040:ℚ), (1169215681/1000546575:ℚ), (656195104/1000546575:ℚ), (4702421/13340621:ℚ), (5165654/28587045:ℚ), (17988091/200109315:ℚ), (3071883/66703105:ℚ), (1192074/66703105:ℚ)]]
def mass(j:Fin 4)(t:ℕ):ℚ:=(masses j).getD t 0
theorem mass_ok:∀ j t,t<ext j→mass j t=rankMass ext entries j t:=by
  intro j t ht
  fin_cases j
  · change t<8 at ht
    have H:∀ v:Fin 8,mass 0 v.val=rankMass ext entries 0 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<2 at ht
    have H:∀ v:Fin 2,mass 1 v.val=rankMass ext entries 1 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<2 at ht
    have H:∀ v:Fin 2,mass 2 v.val=rankMass ext entries 2 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<11 at ht
    have H:∀ v:Fin 11,mass 3 v.val=rankMass ext entries 3 v.val:=by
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
end Multi50Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
