import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint8Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c000:active0 0 → active1 0 → covered 0:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-52/11:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(173/11:ℚ),(-135/11:ℚ),(27/11:ℚ),(64/11:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c001:active0 1 → active1 1 → covered 1:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c002:active0 2 → active1 2 → covered 2:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-1534/1297:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c003:active0 3 → active1 3 → covered 3:=by

  intro H0 H1
  have N:¬active0 3:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c004:active0 4 → active1 4 → covered 4:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/2:ℚ),(1/2:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-3835/2594:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(7859/2594:ℚ),(-15795/5188:ℚ),(5265/5188:ℚ),(1820/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c005:active0 5 → active1 5 → covered 5:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/2:ℚ),(1/2:ℚ),(-1/2:ℚ)] (a.val,b.val,c.val)=(-2301/2594:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(5753/2594:ℚ),(-9477/5188:ℚ),(3159/5188:ℚ),(1092/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c006:active0 6 → active1 6 → covered 6:=by

  intro H0 H1
  have N:¬active0 6:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c007:active0 7 → active1 7 → covered 7:=by

  intro H0 H1
  have N:¬active0 7:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c008:active0 8 → active1 8 → covered 8:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/3:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-1534/1297:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c009:active0 9 → active1 9 → covered 9:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/3:ℚ),(1:ℚ),(-1/3:ℚ)] (a.val,b.val,c.val)=(-1534/3891:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1999/1297:ℚ),(-1053/1297:ℚ),(351/1297:ℚ),(1456/3891:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c010:active0 10 → active1 10 → covered 10:=by

  intro H0 H1
  have N:¬active0 10:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c011:active0 11 → active1 11 → covered 11:=by

  intro H0 H1
  have N:¬active0 11:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c012:active0 12 → active1 12 → covered 12:=by

  intro H0 H1
  have N:¬active0 12:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c013:active0 13 → active1 13 → covered 13:=by

  intro H0 H1
  have N:¬active0 13:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c014:active0 14 → active1 14 → covered 14:=by

  intro H0 H1
  have N:¬active0 14:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c015:active0 15 → active1 15 → covered 15:=by

  intro H0 H1
  have N:¬active0 15:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c016:active0 16 → active1 16 → covered 16:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/3:ℚ),(1/3:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c017:active0 17 → active1 17 → covered 17:=by

  intro H0 H1
  have N:¬active0 17:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c018:active0 18 → active1 18 → covered 18:=by

  intro H0 H1
  have N:¬active0 18:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c019:active0 19 → active1 19 → covered 19:=by

  intro H0 H1
  have N:¬active0 19:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8
