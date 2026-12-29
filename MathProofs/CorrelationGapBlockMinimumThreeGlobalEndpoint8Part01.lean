import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint8Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c020:active0 20 → active1 20 → covered 20:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/5:ℚ),(1/5:ℚ),(1/5:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-1534/6485:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(8591/6485:ℚ),(-3159/6485:ℚ),(1053/6485:ℚ),(1456/6485:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c021:active0 21 → active1 21 → covered 21:=by

  intro H0 H1
  have N:¬active0 21:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c022:active0 22 → active1 22 → covered 22:=by

  intro H0 H1
  have N:¬active0 22:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c023:active0 23 → active1 23 → covered 23:=by

  intro H0 H1
  have N:¬active0 23:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c024:active0 24 → active1 24 → covered 24:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-3068/9079:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(13291/9079:ℚ),(-6318/9079:ℚ),(2106/9079:ℚ),(416/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c025:active0 25 → active1 25 → covered 25:=by

  intro H0 H1
  have N:¬active0 25:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c026:active0 26 → active1 26 → covered 26:=by

  intro H0 H1
  have N:¬active0 26:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c027:active0 27 → active1 27 → covered 27:=by

  intro H0 H1
  have N:¬active0 27:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(5/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c028:active0 28 → active1 28 → covered 28:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-767/1297:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(2350/1297:ℚ),(-3159/2594:ℚ),(1053/2594:ℚ),(728/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c029:active0 29 → active1 29 → covered 29:=by

  intro H0 H1
  have N:¬active0 29:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c030:active0 30 → active1 30 → covered 30:=by

  intro H0 H1
  have N:¬active0 30:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c031:active0 31 → active1 31 → covered 31:=by

  intro H0 H1
  have N:¬active0 31:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c032:active0 32 → active1 32 → covered 32:=by

  intro H0 H1
  have N:¬active0 32:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c033:active0 33 → active1 33 → covered 33:=by

  intro H0 H1
  have N:¬active0 33:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c034:active0 34 → active1 34 → covered 34:=by

  intro H0 H1
  have N:¬active0 34:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c035:active0 35 → active1 35 → covered 35:=by

  intro H0 H1
  have N:¬active0 35:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c036:active0 36 → active1 36 → covered 36:=by

  intro H0 H1
  have N:¬active0 36:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c037:active0 37 → active1 37 → covered 37:=by

  intro H0 H1
  have N:¬active0 37:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c038:active0 38 → active1 38 → covered 38:=by

  intro H0 H1
  have N:¬active0 38:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c039:active0 39 → active1 39 → covered 39:=by

  intro H0 H1
  have N:¬active0 39:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8
