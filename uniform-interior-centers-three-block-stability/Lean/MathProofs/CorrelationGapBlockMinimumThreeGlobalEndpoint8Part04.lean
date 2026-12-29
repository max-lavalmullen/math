import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint8Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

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

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/5:ℚ),(1/5:ℚ),(-1/5:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-1534/6485:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(8591/6485:ℚ),(-3159/6485:ℚ),(1053/6485:ℚ),(1456/6485:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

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

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(-1/2:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-3835/2594:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(7859/2594:ℚ),(-15795/5188:ℚ),(5265/5188:ℚ),(1820/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c089:active0 89 → active1 89 → covered 89:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(-1/2:ℚ),(-1:ℚ),(-1:ℚ),(-1/2:ℚ)] (a.val,b.val,c.val)=(-2301/2594:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(5753/2594:ℚ),(-9477/5188:ℚ),(3159/5188:ℚ),(1092/1297:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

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

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(3/5:ℚ),(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-9204/6485:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(19121/6485:ℚ),(-18954/6485:ℚ),(6318/6485:ℚ),(8736/6485:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c097:active0 97 → active1 97 → covered 97:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(3/5:ℚ),(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(-3/5:ℚ)] (a.val,b.val,c.val)=(-6136/6485:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(14909/6485:ℚ),(-12636/6485:ℚ),(4212/6485:ℚ),(5824/6485:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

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

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP8
