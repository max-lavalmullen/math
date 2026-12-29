import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint3Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP3

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c000:active0 0 → active1 0 → covered 0:=by

  intro H0 H1
  have N:¬active0 0:=by
    change ¬((120/41:ℚ)*(1/2:ℚ)+(∑i,![(-7/41:ℚ),(0:ℚ),(48/41:ℚ),(-96/41:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c001:active0 1 → active1 1 → covered 1:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(8:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(-1:ℚ),(0:ℚ),(2:ℚ),(-4:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(0,3,3),(1,1,1)}:Finset Triple)
  decide +kernel

theorem c002:active0 2 → active1 2 → covered 2:=by

  intro H0 H1
  have N:¬active0 2:=by
    change ¬((48/23:ℚ)*(1/2:ℚ)+(∑i,![(7/23:ℚ),(-16/69:ℚ),(64/69:ℚ),(-112/69:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c003:active0 3 → active1 3 → covered 3:=by

  intro H0 H1
  have N:¬active0 3:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c004:active0 4 → active1 4 → covered 4:=by

  intro H0 H1
  have N:¬active0 4:=by
    change ¬((52/23:ℚ)*(1/2:ℚ)+(∑i,![(15/92:ℚ),(-31/276:ℚ),(131/138:ℚ),(-493/276:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c005:active0 5 → active1 5 → covered 5:=by

  intro H0 H1
  have N:¬active0 5:=by
    change ¬((40/23:ℚ)*(1/2:ℚ)+(∑i,![(31/92:ℚ),(-5/92:ℚ),(33/46:ℚ),(-127/92:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-7/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c006:active0 6 → active1 6 → covered 6:=by

  intro H0 H1
  have N:¬active0 6:=by
    change ¬((30/41:ℚ)*(1/2:ℚ)+(∑i,![(29/41:ℚ),(0:ℚ),(12/41:ℚ),(-24/41:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/4:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c007:active0 7 → active1 7 → covered 7:=by

  intro H0 H1
  have N:¬active0 7:=by
    change ¬((2:ℚ)*(1/2:ℚ)+(∑i,![(1/2:ℚ),(0:ℚ),(1/2:ℚ),(-1:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c008:active0 8 → active1 8 → covered 8:=by

  intro H0 H1
  have N:¬active0 8:=by
    change ¬((48/23:ℚ)*(1/2:ℚ)+(∑i,![(7/23:ℚ),(-16/69:ℚ),(64/69:ℚ),(-112/69:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c009:active0 9 → active1 9 → covered 9:=by

  intro H0 H1
  have N:¬active0 9:=by
    change ¬((32/23:ℚ)*(1/2:ℚ)+(∑i,![(37/69:ℚ),(-32/207:ℚ),(128/207:ℚ),(-224/207:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-4/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c010:active0 10 → active1 10 → covered 10:=by

  intro H0 H1
  have N:¬active0 10:=by
    change ¬((16/23:ℚ)*(1/2:ℚ)+(∑i,![(53/69:ℚ),(-16/207:ℚ),(64/207:ℚ),(-112/207:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c011:active0 11 → active1 11 → covered 11:=by

  intro H0 H1
  have N:¬active0 11:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c012:active0 12 → active1 12 → covered 12:=by

  intro H0 H1
  have N:¬active0 12:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c013:active0 13 → active1 13 → covered 13:=by

  intro H0 H1
  have N:¬active0 13:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c014:active0 14 → active1 14 → covered 14:=by

  intro H0 H1
  have N:¬active0 14:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c015:active0 15 → active1 15 → covered 15:=by

  intro H0 H1
  have N:¬active0 15:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c016:active0 16 → active1 16 → covered 16:=by

  intro H0 H1
  have N:¬active0 16:=by
    change ¬((24/23:ℚ)*(1/2:ℚ)+(∑i,![(15/23:ℚ),(-8/69:ℚ),(32/69:ℚ),(-56/69:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c017:active0 17 → active1 17 → covered 17:=by

  intro H0 H1
  have N:¬active0 17:=by
    change ¬((8/23:ℚ)*(1/2:ℚ)+(∑i,![(61/69:ℚ),(-8/207:ℚ),(32/207:ℚ),(-56/207:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c018:active0 18 → active1 18 → covered 18:=by

  intro H0 H1
  have N:¬active0 18:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/9:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c019:active0 19 → active1 19 → covered 19:=by

  intro H0 H1
  have N:¬active0 19:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP3
