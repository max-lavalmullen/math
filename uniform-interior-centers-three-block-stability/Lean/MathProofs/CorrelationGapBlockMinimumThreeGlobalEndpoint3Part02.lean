import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint3Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP3

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c040:active0 40 → active1 40 → covered 40:=by

  intro H0 H1
  have N:¬active0 40:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c041:active0 41 → active1 41 → covered 41:=by

  intro H0 H1
  have N:¬active0 41:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c042:active0 42 → active1 42 → covered 42:=by

  intro H0 H1
  have N:¬active0 42:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c043:active0 43 → active1 43 → covered 43:=by

  intro H0 H1
  have N:¬active0 43:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c044:active0 44 → active1 44 → covered 44:=by

  intro H0 H1
  have N:¬active0 44:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c045:active0 45 → active1 45 → covered 45:=by

  intro H0 H1
  have N:¬active0 45:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c046:active0 46 → active1 46 → covered 46:=by

  intro H0 H1
  have N:¬active0 46:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c047:active0 47 → active1 47 → covered 47:=by

  intro H0 H1
  have N:¬active0 47:=by
    change ¬((256/115:ℚ)*(1/2:ℚ)+(∑i,![(22/115:ℚ),(-47/345:ℚ),(326/345:ℚ),(-121/69:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-11/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c048:active0 48 → active1 48 → covered 48:=by

  intro H0 H1
  have N:¬active0 48:=by
    change ¬((208/115:ℚ)*(1/2:ℚ)+(∑i,![(38/115:ℚ),(-31/345:ℚ),(262/345:ℚ),(-493/345:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-3/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c049:active0 49 → active1 49 → covered 49:=by

  intro H0 H1
  have N:¬active0 49:=by
    change ¬((24/41:ℚ)*(1/2:ℚ)+(∑i,![(157/205:ℚ),(0:ℚ),(48/205:ℚ),(-96/205:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c050:active0 50 → active1 50 → covered 50:=by

  intro H0 H1
  have N:¬active0 50:=by
    change ¬((8/5:ℚ)*(1/2:ℚ)+(∑i,![(3/5:ℚ),(0:ℚ),(2/5:ℚ),(-4/5:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c051:active0 51 → active1 51 → covered 51:=by

  intro H0 H1
  have N:¬active0 51:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c052:active0 52 → active1 52 → covered 52:=by

  intro H0 H1
  have N:¬active0 52:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c053:active0 53 → active1 53 → covered 53:=by

  intro H0 H1
  have N:¬active0 53:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/5:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c054:active0 54 → active1 54 → covered 54:=by

  intro H0 H1
  have N:¬active0 54:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(11/15:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c055:active0 55 → active1 55 → covered 55:=by

  intro H0 H1
  have N:¬active0 55:=by
    change ¬((48/23:ℚ)*(1/2:ℚ)+(∑i,![(7/23:ℚ),(-16/69:ℚ),(64/69:ℚ),(-112/69:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/3:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c056:active0 56 → active1 56 → covered 56:=by

  intro H0 H1
  have N:¬active0 56:=by
    change ¬((36/23:ℚ)*(1/2:ℚ)+(∑i,![(11/23:ℚ),(-4/23:ℚ),(16/23:ℚ),(-28/23:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/2:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c057:active0 57 → active1 57 → covered 57:=by

  intro H0 H1
  have N:¬active0 57:=by
    change ¬((12/23:ℚ)*(1/2:ℚ)+(∑i,![(19/23:ℚ),(-4/69:ℚ),(16/69:ℚ),(-28/69:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c058:active0 58 → active1 58 → covered 58:=by

  intro H0 H1
  have N:¬active0 58:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c059:active0 59 → active1 59 → covered 59:=by

  intro H0 H1
  have N:¬active0 59:=by
    change ¬((0:ℚ)*(1/2:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/12:ℚ)+(4/3:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP3
