import MathProofs.CorrelationGapBlockMinimumThreeGlobal8

import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroups

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.R8

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

abbrev K:Fin 151 → ℚ:=S8.newK
abbrev D:Fin 151 → Fin 4 → ℚ:=S8.newDual

def S:Fin 3 → Finset Triple:=![{(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)},{(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)},{(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}]

abbrev active0 (i:Fin 151):Prop:=faceActive K D (137/78:ℚ) (4/3:ℚ) i
abbrev active1 (i:Fin 151):Prop:=faceActive K D (13/7:ℚ) (4/3:ℚ) i

def covered (i:Fin 151):Prop:=∃f:Fin 3,∀a b c:Fin 4,a ≤ b → b ≤ c → faceTight K D i (a.val,b.val,c.val) → (a.val,b.val,c.val)∈S f

theorem c000:active0 0 → active1 0 → covered 0:=by

  intro H0 H1
  have N:¬active1 0:=by
    change ¬((-52/11:ℚ)*(13/7:ℚ)+(∑i,![(173/11:ℚ),(-135/11:ℚ),(27/11:ℚ),(64/11:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c001:active0 1 → active1 1 → covered 1:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c002:active0 2 → active1 2 → covered 2:=by

  intro H0 H1
  have N:¬active1 2:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c003:active0 3 → active1 3 → covered 3:=by

  intro H0 H1
  have N:¬active0 3:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c004:active0 4 → active1 4 → covered 4:=by

  intro H0 H1
  have N:¬active1 4:=by
    change ¬((-3835/2594:ℚ)*(13/7:ℚ)+(∑i,![(7859/2594:ℚ),(-15795/5188:ℚ),(5265/5188:ℚ),(1820/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c005:active0 5 → active1 5 → covered 5:=by

  intro H0 H1
  have N:¬active1 5:=by
    change ¬((-2301/2594:ℚ)*(13/7:ℚ)+(∑i,![(5753/2594:ℚ),(-9477/5188:ℚ),(3159/5188:ℚ),(1092/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-7/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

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

  intro H0 H1
  have N:¬active1 8:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c009:active0 9 → active1 9 → covered 9:=by

  intro H0 H1
  have N:¬active1 9:=by
    change ¬((-1534/3891:ℚ)*(13/7:ℚ)+(∑i,![(1999/1297:ℚ),(-1053/1297:ℚ),(351/1297:ℚ),(1456/3891:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-4/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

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

theorem c020:active0 20 → active1 20 → covered 20:=by

  intro H0 H1
  have N:¬active1 20:=by
    change ¬((-1534/6485:ℚ)*(13/7:ℚ)+(∑i,![(8591/6485:ℚ),(-3159/6485:ℚ),(1053/6485:ℚ),(1456/6485:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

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

  intro H0 H1
  have N:¬active1 24:=by
    change ¬((-3068/9079:ℚ)*(13/7:ℚ)+(∑i,![(13291/9079:ℚ),(-6318/9079:ℚ),(2106/9079:ℚ),(416/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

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

  intro H0 H1
  have N:¬active1 28:=by
    change ¬((-767/1297:ℚ)*(13/7:ℚ)+(∑i,![(2350/1297:ℚ),(-3159/2594:ℚ),(1053/2594:ℚ),(728/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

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

theorem c040:active0 40 → active1 40 → covered 40:=by

  intro H0 H1
  have N:¬active0 40:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c041:active0 41 → active1 41 → covered 41:=by

  intro H0 H1
  have N:¬active0 41:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c042:active0 42 → active1 42 → covered 42:=by

  intro H0 H1
  have N:¬active0 42:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c043:active0 43 → active1 43 → covered 43:=by

  intro H0 H1
  have N:¬active0 43:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c044:active0 44 → active1 44 → covered 44:=by

  intro H0 H1
  have N:¬active0 44:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c045:active0 45 → active1 45 → covered 45:=by

  intro H0 H1
  have N:¬active0 45:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c046:active0 46 → active1 46 → covered 46:=by

  intro H0 H1
  have N:¬active0 46:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c047:active0 47 → active1 47 → covered 47:=by

  intro H0 H1
  have N:¬active1 47:=by
    change ¬((-9204/6485:ℚ)*(13/7:ℚ)+(∑i,![(19121/6485:ℚ),(-18954/6485:ℚ),(6318/6485:ℚ),(8736/6485:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-11/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c048:active0 48 → active1 48 → covered 48:=by

  intro H0 H1
  have N:¬active1 48:=by
    change ¬((-6136/6485:ℚ)*(13/7:ℚ)+(∑i,![(14909/6485:ℚ),(-12636/6485:ℚ),(4212/6485:ℚ),(5824/6485:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c049:active0 49 → active1 49 → covered 49:=by

  intro H0 H1
  have N:¬active0 49:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c050:active0 50 → active1 50 → covered 50:=by

  intro H0 H1
  have N:¬active0 50:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c051:active0 51 → active1 51 → covered 51:=by

  intro H0 H1
  have N:¬active0 51:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c052:active0 52 → active1 52 → covered 52:=by

  intro H0 H1
  have N:¬active0 52:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c053:active0 53 → active1 53 → covered 53:=by

  intro H0 H1
  have N:¬active0 53:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c054:active0 54 → active1 54 → covered 54:=by

  intro H0 H1
  have N:¬active0 54:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(11/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c055:active0 55 → active1 55 → covered 55:=by

  intro H0 H1
  have N:¬active1 55:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c056:active0 56 → active1 56 → covered 56:=by

  intro H0 H1
  have N:¬active1 56:=by
    change ¬((-767/1297:ℚ)*(13/7:ℚ)+(∑i,![(2350/1297:ℚ),(-3159/2594:ℚ),(1053/2594:ℚ),(728/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c057:active0 57 → active1 57 → covered 57:=by

  intro H0 H1
  have N:¬active0 57:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c058:active0 58 → active1 58 → covered 58:=by

  intro H0 H1
  have N:¬active0 58:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c059:active0 59 → active1 59 → covered 59:=by

  intro H0 H1
  have N:¬active0 59:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c060:active0 60 → active1 60 → covered 60:=by

  intro H0 H1
  have N:¬active0 60:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c061:active0 61 → active1 61 → covered 61:=by

  intro H0 H1
  have N:¬active0 61:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(7/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c062:active0 62 → active1 62 → covered 62:=by

  intro H0 H1
  have N:¬active0 62:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c063:active0 63 → active1 63 → covered 63:=by

  intro H0 H1
  have N:¬active0 63:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-4/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c064:active0 64 → active1 64 → covered 64:=by

  intro H0 H1
  have N:¬active0 64:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c065:active0 65 → active1 65 → covered 65:=by

  intro H0 H1
  have N:¬active0 65:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c066:active0 66 → active1 66 → covered 66:=by

  intro H0 H1
  have N:¬active0 66:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c067:active0 67 → active1 67 → covered 67:=by

  intro H0 H1
  have N:¬active1 67:=by
    change ¬((-3068/9079:ℚ)*(13/7:ℚ)+(∑i,![(13291/9079:ℚ),(-6318/9079:ℚ),(2106/9079:ℚ),(416/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c068:active0 68 → active1 68 → covered 68:=by

  intro H0 H1
  have N:¬active0 68:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c069:active0 69 → active1 69 → covered 69:=by

  intro H0 H1
  have N:¬active0 69:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c070:active0 70 → active1 70 → covered 70:=by

  intro H0 H1
  have N:¬active0 70:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(5/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c071:active0 71 → active1 71 → covered 71:=by

  intro H0 H1
  have N:¬active1 71:=by
    change ¬((-2301/1297:ℚ)*(13/7:ℚ)+(∑i,![(4456/1297:ℚ),(-9477/2594:ℚ),(3159/2594:ℚ),(2184/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-5/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c072:active0 72 → active1 72 → covered 72:=by

  intro H0 H1
  have N:¬active1 72:=by
    change ¬((-767/1297:ℚ)*(13/7:ℚ)+(∑i,![(2350/1297:ℚ),(-3159/2594:ℚ),(1053/2594:ℚ),(728/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c073:active0 73 → active1 73 → covered 73:=by

  intro H0 H1
  have N:¬active0 73:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c074:active0 74 → active1 74 → covered 74:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c075:active0 75 → active1 75 → covered 75:=by

  intro H0 H1
  have N:¬active0 75:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c076:active0 76 → active1 76 → covered 76:=by

  intro H0 H1
  have N:¬active0 76:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c077:active0 77 → active1 77 → covered 77:=by

  intro H0 H1
  have N:¬active0 77:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c078:active0 78 → active1 78 → covered 78:=by

  intro H0 H1
  have N:¬active0 78:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c079:active0 79 → active1 79 → covered 79:=by

  intro H0 H1
  have N:¬active0 79:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(5/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c080:active0 80 → active1 80 → covered 80:=by

  intro H0 H1
  have N:¬active0 80:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-5/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c081:active0 81 → active1 81 → covered 81:=by

  intro H0 H1
  have N:¬active0 81:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c082:active0 82 → active1 82 → covered 82:=by

  intro H0 H1
  have N:¬active0 82:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c083:active0 83 → active1 83 → covered 83:=by

  intro H0 H1
  have N:¬active0 83:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c084:active0 84 → active1 84 → covered 84:=by

  intro H0 H1
  have N:¬active1 84:=by
    change ¬((-1534/6485:ℚ)*(13/7:ℚ)+(∑i,![(8591/6485:ℚ),(-3159/6485:ℚ),(1053/6485:ℚ),(1456/6485:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c085:active0 85 → active1 85 → covered 85:=by

  intro H0 H1
  have N:¬active0 85:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c086:active0 86 → active1 86 → covered 86:=by

  intro H0 H1
  have N:¬active0 86:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c087:active0 87 → active1 87 → covered 87:=by

  intro H0 H1
  have N:¬active0 87:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c088:active0 88 → active1 88 → covered 88:=by

  intro H0 H1
  have N:¬active1 88:=by
    change ¬((-3835/2594:ℚ)*(13/7:ℚ)+(∑i,![(7859/2594:ℚ),(-15795/5188:ℚ),(5265/5188:ℚ),(1820/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c089:active0 89 → active1 89 → covered 89:=by

  intro H0 H1
  have N:¬active1 89:=by
    change ¬((-2301/2594:ℚ)*(13/7:ℚ)+(∑i,![(5753/2594:ℚ),(-9477/5188:ℚ),(3159/5188:ℚ),(1092/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-7/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c090:active0 90 → active1 90 → covered 90:=by

  intro H0 H1
  have N:¬active0 90:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c091:active0 91 → active1 91 → covered 91:=by

  intro H0 H1
  have N:¬active0 91:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c092:active0 92 → active1 92 → covered 92:=by

  intro H0 H1
  have N:¬active0 92:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c093:active0 93 → active1 93 → covered 93:=by

  intro H0 H1
  have N:¬active0 93:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c094:active0 94 → active1 94 → covered 94:=by

  intro H0 H1
  have N:¬active0 94:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c095:active0 95 → active1 95 → covered 95:=by

  intro H0 H1
  have N:¬active0 95:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c096:active0 96 → active1 96 → covered 96:=by

  intro H0 H1
  have N:¬active1 96:=by
    change ¬((-9204/6485:ℚ)*(13/7:ℚ)+(∑i,![(19121/6485:ℚ),(-18954/6485:ℚ),(6318/6485:ℚ),(8736/6485:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-11/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c097:active0 97 → active1 97 → covered 97:=by

  intro H0 H1
  have N:¬active1 97:=by
    change ¬((-6136/6485:ℚ)*(13/7:ℚ)+(∑i,![(14909/6485:ℚ),(-12636/6485:ℚ),(4212/6485:ℚ),(5824/6485:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c098:active0 98 → active1 98 → covered 98:=by

  intro H0 H1
  have N:¬active0 98:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c099:active0 99 → active1 99 → covered 99:=by

  intro H0 H1
  have N:¬active0 99:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c100:active0 100 → active1 100 → covered 100:=by

  intro H0 H1
  have N:¬active0 100:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c101:active0 101 → active1 101 → covered 101:=by

  intro H0 H1
  have N:¬active0 101:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c102:active0 102 → active1 102 → covered 102:=by

  intro H0 H1
  have N:¬active0 102:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c103:active0 103 → active1 103 → covered 103:=by

  intro H0 H1
  have N:¬active0 103:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(11/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c104:active0 104 → active1 104 → covered 104:=by

  intro H0 H1
  have N:¬active1 104:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c105:active0 105 → active1 105 → covered 105:=by

  intro H0 H1
  have N:¬active0 105:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c106:active0 106 → active1 106 → covered 106:=by

  intro H0 H1
  have N:¬active1 106:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c107:active0 107 → active1 107 → covered 107:=by

  intro H0 H1
  have N:¬active0 107:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c108:active0 108 → active1 108 → covered 108:=by

  intro H0 H1
  have N:¬active0 108:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c109:active0 109 → active1 109 → covered 109:=by

  intro H0 H1
  have N:¬active0 109:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c110:active0 110 → active1 110 → covered 110:=by

  intro H0 H1
  have N:¬active0 110:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c111:active0 111 → active1 111 → covered 111:=by

  intro H0 H1
  have N:¬active0 111:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c112:active0 112 → active1 112 → covered 112:=by

  intro H0 H1
  have N:¬active1 112:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c113:active0 113 → active1 113 → covered 113:=by

  intro H0 H1
  have N:¬active1 113:=by
    change ¬((-767/1297:ℚ)*(13/7:ℚ)+(∑i,![(2350/1297:ℚ),(-3159/2594:ℚ),(1053/2594:ℚ),(728/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c114:active0 114 → active1 114 → covered 114:=by

  intro H0 H1
  have N:¬active0 114:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c115:active0 115 → active1 115 → covered 115:=by

  intro H0 H1
  have N:¬active0 115:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c116:active0 116 → active1 116 → covered 116:=by

  intro H0 H1
  have N:¬active1 116:=by
    change ¬((-1534/1297:ℚ)*(13/7:ℚ)+(∑i,![(3403/1297:ℚ),(-3159/1297:ℚ),(1053/1297:ℚ),(1456/1297:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c117:active0 117 → active1 117 → covered 117:=by

  intro H0 H1
  have N:¬active1 117:=by
    change ¬((-1534/3891:ℚ)*(13/7:ℚ)+(∑i,![(1999/1297:ℚ),(-1053/1297:ℚ),(351/1297:ℚ),(1456/3891:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-4/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H1).elim

theorem c118:active0 118 → active1 118 → covered 118:=by

  intro H0 H1
  have N:¬active0 118:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c119:active0 119 → active1 119 → covered 119:=by

  intro H0 H1
  have N:¬active0 119:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c120:active0 120 → active1 120 → covered 120:=by

  intro H0 H1
  have N:¬active0 120:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c121:active0 121 → active1 121 → covered 121:=by

  intro H0 H1
  have N:¬active0 121:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c122:active0 122 → active1 122 → covered 122:=by

  intro H0 H1
  have N:¬active0 122:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c123:active0 123 → active1 123 → covered 123:=by

  intro H0 H1
  have N:¬active0 123:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-5/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c124:active0 124 → active1 124 → covered 124:=by

  intro H0 H1
  have N:¬active0 124:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/21:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c125:active0 125 → active1 125 → covered 125:=by

  intro H0 H1
  have N:¬active0 125:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c126:active0 126 → active1 126 → covered 126:=by

  intro H0 H1
  have N:¬active0 126:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/7:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c127:active0 127 → active1 127 → covered 127:=by

  intro H0 H1
  have N:¬active0 127:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-4/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c128:active0 128 → active1 128 → covered 128:=by

  intro H0 H1
  have N:¬active0 128:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c129:active0 129 → active1 129 → covered 129:=by

  intro H0 H1
  have N:¬active0 129:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c130:active0 130 → active1 130 → covered 130:=by

  intro H0 H1
  have N:¬active0 130:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c131:active0 131 → active1 131 → covered 131:=by

  intro _ _
  refine ⟨2,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1/3:ℚ),(-1/3:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c132:active0 132 → active1 132 → covered 132:=by

  intro H0 H1
  have N:¬active0 132:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c133:active0 133 → active1 133 → covered 133:=by

  intro H0 H1
  have N:¬active0 133:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c134:active0 134 → active1 134 → covered 134:=by

  intro H0 H1
  have N:¬active0 134:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c135:active0 135 → active1 135 → covered 135:=by

  intro H0 H1
  have N:¬active0 135:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c136:active0 136 → active1 136 → covered 136:=by

  intro H0 H1
  have N:¬active0 136:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c137:active0 137 → active1 137 → covered 137:=by

  intro H0 H1
  have N:¬active0 137:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c138:active0 138 → active1 138 → covered 138:=by

  intro H0 H1
  have N:¬active0 138:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c139:active0 139 → active1 139 → covered 139:=by

  intro H0 H1
  have N:¬active0 139:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c140:active0 140 → active1 140 → covered 140:=by

  intro H0 H1
  have N:¬active0 140:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c141:active0 141 → active1 141 → covered 141:=by

  intro H0 H1
  have N:¬active0 141:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c142:active0 142 → active1 142 → covered 142:=by

  intro H0 H1
  have N:¬active0 142:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c143:active0 143 → active1 143 → covered 143:=by

  intro H0 H1
  have N:¬active0 143:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c144:active0 144 → active1 144 → covered 144:=by

  intro H0 H1
  have N:¬active0 144:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c145:active0 145 → active1 145 → covered 145:=by

  intro H0 H1
  have N:¬active0 145:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(7/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c146:active0 146 → active1 146 → covered 146:=by

  intro H0 H1
  have N:¬active0 146:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c147:active0 147 → active1 147 → covered 147:=by

  intro H0 H1
  have N:¬active0 147:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c148:active0 148 → active1 148 → covered 148:=by

  intro H0 H1
  have N:¬active0 148:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c149:active0 149 → active1 149 → covered 149:=by

  intro H0 H1
  have N:¬active0 149:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c150:active0 150 → active1 150 → covered 150:=by

  intro H0 H1
  have N:¬active0 150:=by
    change ¬((0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem cover (i:Fin 151):active0 i → active1 i → covered i:=by
  fin_cases i
  · exact c000
  · exact c001
  · exact c002
  · exact c003
  · exact c004
  · exact c005
  · exact c006
  · exact c007
  · exact c008
  · exact c009
  · exact c010
  · exact c011
  · exact c012
  · exact c013
  · exact c014
  · exact c015
  · exact c016
  · exact c017
  · exact c018
  · exact c019
  · exact c020
  · exact c021
  · exact c022
  · exact c023
  · exact c024
  · exact c025
  · exact c026
  · exact c027
  · exact c028
  · exact c029
  · exact c030
  · exact c031
  · exact c032
  · exact c033
  · exact c034
  · exact c035
  · exact c036
  · exact c037
  · exact c038
  · exact c039
  · exact c040
  · exact c041
  · exact c042
  · exact c043
  · exact c044
  · exact c045
  · exact c046
  · exact c047
  · exact c048
  · exact c049
  · exact c050
  · exact c051
  · exact c052
  · exact c053
  · exact c054
  · exact c055
  · exact c056
  · exact c057
  · exact c058
  · exact c059
  · exact c060
  · exact c061
  · exact c062
  · exact c063
  · exact c064
  · exact c065
  · exact c066
  · exact c067
  · exact c068
  · exact c069
  · exact c070
  · exact c071
  · exact c072
  · exact c073
  · exact c074
  · exact c075
  · exact c076
  · exact c077
  · exact c078
  · exact c079
  · exact c080
  · exact c081
  · exact c082
  · exact c083
  · exact c084
  · exact c085
  · exact c086
  · exact c087
  · exact c088
  · exact c089
  · exact c090
  · exact c091
  · exact c092
  · exact c093
  · exact c094
  · exact c095
  · exact c096
  · exact c097
  · exact c098
  · exact c099
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150

theorem w0:∃i:Fin 151,active0 i∧active1 i∧∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S 0 → faceTight K D i (a.val,b.val,c.val):=by
  refine ⟨1,?_,?_,?_⟩

  · change (0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ)
    decide +kernel

  · change (0:ℚ)*(13/7:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ)
    decide +kernel

  · change ∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i)
    decide +kernel

theorem w1:∃i:Fin 151,active0 i∧active1 i∧∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S 1 → faceTight K D i (a.val,b.val,c.val):=by
  refine ⟨16,?_,?_,?_⟩

  · change (0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ)
    decide +kernel

  · change (0:ℚ)*(13/7:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ)
    decide +kernel

  · change ∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → rewardQ roots ![(-1:ℚ),(-1/3:ℚ),(1/3:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i)
    decide +kernel

theorem w2:∃i:Fin 151,active0 i∧active1 i∧∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S 2 → faceTight K D i (a.val,b.val,c.val):=by
  refine ⟨131,?_,?_,?_⟩

  · change (0:ℚ)*(137/78:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ)
    decide +kernel

  · change (0:ℚ)*(13/7:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ)
    decide +kernel

  · change ∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → rewardQ roots ![(1:ℚ),(1/3:ℚ),(-1/3:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i)
    decide +kernel

theorem witness (f:Fin 3):∃i:Fin 151,active0 i∧active1 i∧∀a b c:Fin 4,a ≤ b → b ≤ c → (a.val,b.val,c.val)∈S f → faceTight K D i (a.val,b.val,c.val):=by
  fin_cases f
  · exact w0
  · exact w1
  · exact w2

theorem supported_classification (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (lo:((137/78:ℚ):ℝ) < (∑x,p x*gridProd x))(hi:(∑x,p x*gridProd x) < ((13/7:ℚ):ℝ)):
    (∀t:ℝ,0 ≤ t → t ≤ 1/6 → ((0:ℚ):ℝ)*((∑x,p x*gridProd x)-1/3)+((2/3:ℚ):ℝ) ≤ tvDistance p (massN pt (weight t))) ↔ ∃f:Fin 3,supportedOn p (S f):=by
  have H:=interior_face_table K D (137/78:ℚ) (13/7:ℚ) (4/3:ℚ) (4/3:ℚ) (by norm_num)
    S8.all_cert S8.dual_endpoint0 S8.dual_endpoint1 p pn mom (∑x,p x*gridProd x) rfl (by exact_mod_cast lo) (by exact_mod_cast hi)
  have E:(((4/3:ℚ):ℝ)+(((4/3:ℚ):ℝ)-((4/3:ℚ):ℝ))*(((∑x,p x*gridProd x)-((137/78:ℚ):ℝ))/(((13/7:ℚ):ℝ)-((137/78:ℚ):ℝ))))/2=((0:ℚ):ℝ)*((∑x,p x*gridProd x)-1/3)+((2/3:ℚ):ℝ):=by push_cast <;> norm_num <;> ring
  change (∀t:ℝ,0 ≤ t → t ≤ 1/6 → _ ≤ tvDistance p (massN pt (weight t))) ↔ _ at H
  rw [E] at H
  exact H.trans (maximal_support_iff K D (137/78:ℚ) (13/7:ℚ) (4/3:ℚ) (4/3:ℚ) S p cover witness)

theorem gap0 (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)(hp:supportedOn p (S 0)):
    ((1/6:ℚ):ℝ) ≤ (∑x,p x*gridProd x)-1/3∧(∑x,p x*gridProd x)-1/3 ≤ ((32/21:ℚ):ℝ):=by
  have L:=supported_product_bound p pn mom (S 0) hp (-1) ![(-7/4:ℚ),(3/2:ℚ),(1/4:ℚ),(-3/2:ℚ)] (-1/2:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (-1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(-7/4:ℚ),(3/2:ℚ),(1/4:ℚ),(-3/2:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  have U:=supported_product_bound p pn mom (S 0) hp 1 ![(18/7:ℚ),(-15/7:ℚ),(3/7:ℚ),(25/21:ℚ)] (13/7:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(18/7:ℚ),(-15/7:ℚ),(3/7:ℚ),(25/21:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  push_cast at L U ⊢
  constructor <;> linarith only [L,U]

theorem gap1 (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)(hp:supportedOn p (S 1)):
    ((4/9:ℚ):ℝ) ≤ (∑x,p x*gridProd x)-1/3∧(∑x,p x*gridProd x)-1/3 ≤ ((202/177:ℚ):ℝ):=by
  have L:=supported_product_bound p pn mom (S 1) hp (-1) ![(-1/3:ℚ),(-1/9:ℚ),(4/9:ℚ),(-7/9:ℚ)] (-7/9:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (-1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(-1/3:ℚ),(-1/9:ℚ),(4/9:ℚ),(-7/9:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  have U:=supported_product_bound p pn mom (S 1) hp 1 ![(81/59:ℚ),(-243/118:ℚ),(81/118:ℚ),(56/59:ℚ)] (87/59:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(81/59:ℚ),(-243/118:ℚ),(81/118:ℚ),(56/59:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  push_cast at L U ⊢
  constructor <;> linarith only [L,U]

theorem gap2 (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)(hp:supportedOn p (S 2)):
    ((23/57:ℚ):ℝ) ≤ (∑x,p x*gridProd x)-1/3∧(∑x,p x*gridProd x)-1/3 ≤ ((202/177:ℚ):ℝ):=by
  have L:=supported_product_bound p pn mom (S 2) hp (-1) ![(0:ℚ),(-4/19:ℚ),(8/19:ℚ),(-14/19:ℚ)] (-14/19:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (-1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(0:ℚ),(-4/19:ℚ),(8/19:ℚ),(-14/19:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  have U:=supported_product_bound p pn mom (S 2) hp 1 ![(81/59:ℚ),(-243/118:ℚ),(81/118:ℚ),(56/59:ℚ)] (87/59:ℚ)
    (by change ∀u v w:Fin 4,u ≤ v → v ≤ w → (u.val,v.val,w.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple) → (1:ℚ)*(u.val:ℚ)*v.val*w.val ≤ ∑i,![(81/59:ℚ),(-243/118:ℚ),(81/118:ℚ),(56/59:ℚ)] i*featureQ (u.val,v.val,w.val) i;decide +kernel) (by decide +kernel)
  push_cast at L U ⊢
  constructor <;> linarith only [L,U]

theorem unique_support (p:SortedGrid 3 → ℝ)(pn:∀x,0 ≤ p x)(mom:GridMoments p)
    (lo:((137/78:ℚ):ℝ) < (∑x,p x*gridProd x))(hi:(∑x,p x*gridProd x) < ((13/7:ℚ):ℝ)):
    (∀t:ℝ,0 ≤ t → t ≤ 1/6 → ((0:ℚ):ℝ)*((∑x,p x*gridProd x)-1/3)+((2/3:ℚ):ℝ) ≤ tvDistance p (massN pt (weight t))) ↔ supportedOn p (S 0):=by
  rw [supported_classification p pn mom lo hi]
  constructor
  · rintro ⟨i,H⟩
    fin_cases i

    · exact H

    · have R:=gap1 p pn mom H
      exfalso
      push_cast at R lo hi
      linarith only [R.1,R.2,lo,hi]

    · have R:=gap2 p pn mom H
      exfalso
      push_cast at R lo hi
      linarith only [R.1,R.2,lo,hi]

  · exact fun H=> ⟨0,H⟩
#print axioms unique_support
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.R8
