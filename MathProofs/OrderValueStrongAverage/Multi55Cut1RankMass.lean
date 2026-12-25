import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0000
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0001
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0002
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0003
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0004
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0005
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0006
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0007
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0100
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0200
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0300
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0400
import MathProofs.OrderValueStrongAverage.Multi55Cut1RankCell0500
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_ok:∀ j t,t<ext j→mass j t=rankMass ext entries j t:=by
  intro j t ht
  fin_cases j
  · change t<8 at ht
    change mass 0 t = rankMass ext entries 0 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 0 t ht]
    have H:∀ v:Fin 8,mass 0 v.val=sliceMass ext entries 0 v.val:=by
      intro v
      fin_cases v
      · exact mass_0_0
      · exact mass_0_1
      · exact mass_0_2
      · exact mass_0_3
      · exact mass_0_4
      · exact mass_0_5
      · exact mass_0_6
      · exact mass_0_7
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 1 t = rankMass ext entries 1 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 1 t ht]
    have H:∀ v:Fin 2,mass 1 v.val=sliceMass ext entries 1 v.val:=by
      intro v
      fin_cases v
      · exact mass_1_0
      · exact mass_1_1
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 2 t = rankMass ext entries 2 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 2 t ht]
    have H:∀ v:Fin 2,mass 2 v.val=sliceMass ext entries 2 v.val:=by
      intro v
      fin_cases v
      · exact mass_2_0
      · exact mass_2_1
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 3 t = rankMass ext entries 3 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 3 t ht]
    have H:∀ v:Fin 2,mass 3 v.val=sliceMass ext entries 3 v.val:=by
      intro v
      fin_cases v
      · exact mass_3_0
      · exact mass_3_1
    exact H ⟨t,ht⟩
  · change t<2 at ht
    change mass 4 t = rankMass ext entries 4 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 4 t ht]
    have H:∀ v:Fin 2,mass 4 v.val=sliceMass ext entries 4 v.val:=by
      intro v
      fin_cases v
      · exact mass_4_0
      · exact mass_4_1
    exact H ⟨t,ht⟩
  · change t<16 at ht
    change mass 5 t = rankMass ext entries 5 t
    rw [←sliceMass_eq ext entries (by decide +kernel) 5 t ht]
    have H:∀ v:Fin 16,mass 5 v.val=sliceMass ext entries 5 v.val:=by
      intro v
      fin_cases v
      · exact mass_5_0
      · exact mass_5_1
      · exact mass_5_2
      · exact mass_5_3
      · exact mass_5_4
      · exact mass_5_5
      · exact mass_5_6
      · exact mass_5_7
      · exact mass_5_8
      · exact mass_5_9
      · exact mass_5_10
      · exact mass_5_11
      · exact mass_5_12
      · exact mass_5_13
      · exact mass_5_14
      · exact mass_5_15
    exact H ⟨t,ht⟩
#print axioms mass_ok

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
