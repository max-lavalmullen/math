import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint8Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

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

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1/7:ℚ),(1/7:ℚ),(-1/7:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-3068/9079:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(13291/9079:ℚ),(-6318/9079:ℚ),(2106/9079:ℚ),(416/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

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

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(-1:ℚ),(-1:ℚ),(0:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-2301/1297:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(4456/1297:ℚ),(-9477/2594:ℚ),(3159/2594:ℚ),(2184/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c072:active0 72 → active1 72 → covered 72:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(0:ℚ),(-1:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ)] (a.val,b.val,c.val)=(-767/1297:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(2350/1297:ℚ),(-3159/2594:ℚ),(1053/2594:ℚ),(728/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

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

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8
