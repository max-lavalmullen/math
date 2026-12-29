import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint2Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c060:active0 60 → active1 60 → covered 60:=by

  intro H0 H1
  have N:¬active0 60:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/4:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c061:active0 61 → active1 61 → covered 61:=by

  intro H0 H1
  have N:¬active0 61:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(7/12:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c062:active0 62 → active1 62 → covered 62:=by

  intro H0 H1
  have N:¬active0 62:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/4:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c063:active0 63 → active1 63 → covered 63:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/5:ℚ),(-1/5:ℚ),(1/5:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(32/35:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(103/175:ℚ),(0:ℚ),(72/175:ℚ),(-136/175:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c064:active0 64 → active1 64 → covered 64:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/5:ℚ),(-1/5:ℚ),(1/5:ℚ),(1:ℚ),(-1/5:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c065:active0 65 → active1 65 → covered 65:=by

  intro H0 H1
  have N:¬active0 65:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/15:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c066:active0 66 → active1 66 → covered 66:=by

  intro H0 H1
  have N:¬active0 66:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/5:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c067:active0 67 → active1 67 → covered 67:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(360/287:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(143/287:ℚ),(0:ℚ),(144/287:ℚ),(-288/287:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c068:active0 68 → active1 68 → covered 68:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1:ℚ),(-1/7:ℚ)] (a.val,b.val,c.val)=(120/287:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(239/287:ℚ),(0:ℚ),(48/287:ℚ),(-96/287:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c069:active0 69 → active1 69 → covered 69:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1:ℚ),(1/7:ℚ)] (a.val,b.val,c.val)=(40/287:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(271/287:ℚ),(0:ℚ),(16/287:ℚ),(-32/287:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c070:active0 70 → active1 70 → covered 70:=by

  intro H0 H1
  have N:¬active0 70:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(5/21:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c071:active0 71 → active1 71 → covered 71:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(-1:ℚ),(-1:ℚ),(0:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(100/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1/41:ℚ),(0:ℚ),(40/41:ℚ),(-80/41:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c072:active0 72 → active1 72 → covered 72:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(-1:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ)] (a.val,b.val,c.val)=(60/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(17/41:ℚ),(0:ℚ),(24/41:ℚ),(-48/41:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c073:active0 73 → active1 73 → covered 73:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(-1:ℚ),(-1:ℚ),(0:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(4:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(0:ℚ),(0:ℚ),(1:ℚ),(-2:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(0,3,3),(1,1,1)}:Finset Triple)
  decide +kernel

theorem c074:active0 74 → active1 74 → covered 74:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(40/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(25/41:ℚ),(0:ℚ),(16/41:ℚ),(-32/41:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c075:active0 75 → active1 75 → covered 75:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c076:active0 76 → active1 76 → covered 76:=by

  intro H0 H1
  have N:¬active0 76:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c077:active0 77 → active1 77 → covered 77:=by

  intro H0 H1
  have N:¬active0 77:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c078:active0 78 → active1 78 → covered 78:=by

  intro H0 H1
  have N:¬active0 78:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c079:active0 79 → active1 79 → covered 79:=by

  intro H0 H1
  have N:¬active0 79:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(5/6:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2
