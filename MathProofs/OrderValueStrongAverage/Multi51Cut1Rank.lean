import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi51Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 3→List ℚ:=![[(0:ℚ), (1054118/84525:ℚ), (252512/52969:ℚ), (538967/567525:ℚ), (122408/794535:ℚ), (335192/22511825:ℚ), (50908/67535475:ℚ), (143/9647925:ℚ)], [(0:ℚ), (33565811/19295850:ℚ), (2579803/45023650:ℚ)], [(0:ℚ), (6268079332/1133952785:ℚ), (3890546896/1133952785:ℚ), (138791704/66703105:ℚ), (409598961/333515525:ℚ), (234252744/333515525:ℚ), (739288/1905803:ℚ), (2770284/13340621:ℚ), (321842/2900135:ℚ), (4232492/66703105:ℚ), (2168388/66703105:ℚ), (841464/66703105:ℚ)]]
def mass(j:Fin 3)(t:ℕ):ℚ:=(masses j).getD t 0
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
  · change t<3 at ht
    change mass 1 t = rankMass ext entries 1 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 1 t ht]
    have H:∀ v:Fin 3,mass 1 v.val=sliceMass ext entries 1 v.val:=by
      intro v
      fin_cases v <;> decide +kernel
    exact H ⟨t,ht⟩
  · change t<12 at ht
    change mass 2 t = rankMass ext entries 2 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 2 t ht]
    have H:∀ v:Fin 12,mass 2 v.val=sliceMass ext entries 2 v.val:=by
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
end Multi51Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
