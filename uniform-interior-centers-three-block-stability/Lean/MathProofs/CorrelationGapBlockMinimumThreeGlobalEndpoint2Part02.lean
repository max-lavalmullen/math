import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint2Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c040:active0 40 → active1 40 → covered 40:=by

  intro H0 H1
  have N:¬active0 40:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c041:active0 41 → active1 41 → covered 41:=by

  intro H0 H1
  have N:¬active0 41:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c042:active0 42 → active1 42 → covered 42:=by

  intro H0 H1
  have N:¬active0 42:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c043:active0 43 → active1 43 → covered 43:=by

  intro _ _
  refine ⟨2,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(1:ℚ),(1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c044:active0 44 → active1 44 → covered 44:=by

  intro H0 H1
  have N:¬active0 44:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c045:active0 45 → active1 45 → covered 45:=by

  intro H0 H1
  have N:¬active0 45:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c046:active0 46 → active1 46 → covered 46:=by

  intro H0 H1
  have N:¬active0 46:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c047:active0 47 → active1 47 → covered 47:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(3/5:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(82/35:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(-3/700:ℚ),(0:ℚ),(703/700:ℚ),(-1359/700:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c048:active0 48 → active1 48 → covered 48:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(3/5:ℚ),(-3/5:ℚ)] (a.val,b.val,c.val)=(66/35:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(141/700:ℚ),(0:ℚ),(559/700:ℚ),(-1087/700:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c049:active0 49 → active1 49 → covered 49:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(3/5:ℚ),(3/5:ℚ)] (a.val,b.val,c.val)=(24/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(157/205:ℚ),(0:ℚ),(48/205:ℚ),(-96/205:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c050:active0 50 → active1 50 → covered 50:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(3/5:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(8/5:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3/5:ℚ),(0:ℚ),(2/5:ℚ),(-4/5:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(0,3,3),(1,1,1)}:Finset Triple)
  decide +kernel

theorem c051:active0 51 → active1 51 → covered 51:=by

  intro H0 H1
  have N:¬active0 51:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/15:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c052:active0 52 → active1 52 → covered 52:=by

  intro H0 H1
  have N:¬active0 52:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/5:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c053:active0 53 → active1 53 → covered 53:=by

  intro H0 H1
  have N:¬active0 53:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/5:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c054:active0 54 → active1 54 → covered 54:=by

  intro H0 H1
  have N:¬active0 54:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(11/15:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c055:active0 55 → active1 55 → covered 55:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/2:ℚ),(-1:ℚ),(-1/2:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(16/7:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(-1/35:ℚ),(0:ℚ),(36/35:ℚ),(-68/35:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c056:active0 56 → active1 56 → covered 56:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/2:ℚ),(-1:ℚ),(-1/2:ℚ),(1:ℚ),(-1/2:ℚ)] (a.val,b.val,c.val)=(12/7:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(8/35:ℚ),(0:ℚ),(27/35:ℚ),(-51/35:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c057:active0 57 → active1 57 → covered 57:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/2:ℚ),(-1:ℚ),(-1/2:ℚ),(1:ℚ),(1/2:ℚ)] (a.val,b.val,c.val)=(4/7:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(26/35:ℚ),(0:ℚ),(9/35:ℚ),(-17/35:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c058:active0 58 → active1 58 → covered 58:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/2:ℚ),(-1:ℚ),(-1/2:ℚ),(1:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c059:active0 59 → active1 59 → covered 59:=by

  intro H0 H1
  have N:¬active0 59:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/12:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2
