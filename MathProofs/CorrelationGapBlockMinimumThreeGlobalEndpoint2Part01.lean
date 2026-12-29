import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint2Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c020:active0 20 → active1 20 → covered 20:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/5:ℚ),(1/5:ℚ),(1/5:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(48/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(109/205:ℚ),(0:ℚ),(96/205:ℚ),(-192/205:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c021:active0 21 → active1 21 → covered 21:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/5:ℚ),(1/5:ℚ),(1/5:ℚ),(-1/5:ℚ)] (a.val,b.val,c.val)=(16/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(173/205:ℚ),(0:ℚ),(32/205:ℚ),(-64/205:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c022:active0 22 → active1 22 → covered 22:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/5:ℚ),(1/5:ℚ),(1/5:ℚ),(1/5:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c023:active0 23 → active1 23 → covered 23:=by

  intro H0 H1
  have N:¬active0 23:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/15:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c024:active0 24 → active1 24 → covered 24:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(360/287:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(143/287:ℚ),(0:ℚ),(144/287:ℚ),(-288/287:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c025:active0 25 → active1 25 → covered 25:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1/7:ℚ)] (a.val,b.val,c.val)=(120/287:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(239/287:ℚ),(0:ℚ),(48/287:ℚ),(-96/287:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c026:active0 26 → active1 26 → covered 26:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(1/7:ℚ)] (a.val,b.val,c.val)=(40/287:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(271/287:ℚ),(0:ℚ),(16/287:ℚ),(-32/287:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c027:active0 27 → active1 27 → covered 27:=by

  intro H0 H1
  have N:¬active0 27:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(5/21:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c028:active0 28 → active1 28 → covered 28:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(60/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(17/41:ℚ),(0:ℚ),(24/41:ℚ),(-48/41:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c029:active0 29 → active1 29 → covered 29:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)] (a.val,b.val,c.val)=(20/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(33/41:ℚ),(0:ℚ),(8/41:ℚ),(-16/41:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c030:active0 30 → active1 30 → covered 30:=by

  intro H0 H1
  have N:¬active0 30:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c031:active0 31 → active1 31 → covered 31:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(1/3:ℚ),(1:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c032:active0 32 → active1 32 → covered 32:=by

  intro H0 H1
  have N:¬active0 32:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/9:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c033:active0 33 → active1 33 → covered 33:=by

  intro H0 H1
  have N:¬active0 33:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/9:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c034:active0 34 → active1 34 → covered 34:=by

  intro H0 H1
  have N:¬active0 34:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c035:active0 35 → active1 35 → covered 35:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(1/2:ℚ),(1:ℚ),(1/2:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c036:active0 36 → active1 36 → covered 36:=by

  intro H0 H1
  have N:¬active0 36:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c037:active0 37 → active1 37 → covered 37:=by

  intro H0 H1
  have N:¬active0 37:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c038:active0 38 → active1 38 → covered 38:=by

  intro H0 H1
  have N:¬active0 38:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c039:active0 39 → active1 39 → covered 39:=by

  intro _ _
  refine ⟨2,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2
