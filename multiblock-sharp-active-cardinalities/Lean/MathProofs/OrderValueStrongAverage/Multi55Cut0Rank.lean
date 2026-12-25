import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi55Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 5→List ℚ:=![[(0:ℚ), (841556/62275:ℚ), (224717/43725:ℚ), (1989797/1486650:ℚ), (2113/13515:ℚ), (1046/67575:ℚ), (11/13515:ℚ), (8/473025:ℚ)], [(0:ℚ), (162260269/177857400:ℚ)], [(0:ℚ), (28506189251/31907617560:ℚ)], [(0:ℚ), (202869019676/219364870725:ℚ)], [(0:ℚ), (6583080921614986/1160220801264525:ℚ), (310846480485173/89247753943425:ℚ), (6931704617998/3305472368275:ℚ), (1434639900082978/1160220801264525:ℚ), (6957061783006/9749754632475:ℚ), (1311192011891/3249918210825:ℚ), (15313574723114/68248282427325:ℚ), (647202760648/5249867879025:ℚ), (28807338566/429234480675:ℚ), (2730085472672/68248282427325:ℚ), (320500846628/13649656485465:ℚ), (101794492796/7583142491925:ℚ), (4230587918/583318653225:ℚ), (82159610/23332746129:ℚ), (10111952/7777582043:ℚ)]]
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
  · change t<16 at ht
    change mass 4 t = rankMass ext entries 4 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 4 t ht]
    have H:∀ v:Fin 16,mass 4 v.val=sliceMass ext entries 4 v.val:=by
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
end Multi55Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
