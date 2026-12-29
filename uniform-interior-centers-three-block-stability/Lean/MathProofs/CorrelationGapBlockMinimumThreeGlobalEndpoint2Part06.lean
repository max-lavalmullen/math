import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint2Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c120:active0 120 → active1 120 → covered 120:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(44/71:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(-12/71:ℚ),(20/71:ℚ),(-32/71:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c121:active0 121 → active1 121 → covered 121:=by

  intro H0 H1
  have N:¬active0 121:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c122:active0 122 → active1 122 → covered 122:=by

  intro H0 H1
  have N:¬active0 122:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c123:active0 123 → active1 123 → covered 123:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1/7:ℚ),(-1/7:ℚ),(1/7:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(760/889:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(-160/889:ℚ),(320/889:ℚ),(-80/127:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c124:active0 124 → active1 124 → covered 124:=by

  intro H0 H1
  have N:¬active0 124:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/21:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c125:active0 125 → active1 125 → covered 125:=by

  intro H0 H1
  have N:¬active0 125:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/7:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c126:active0 126 → active1 126 → covered 126:=by

  intro H0 H1
  have N:¬active0 126:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/7:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c127:active0 127 → active1 127 → covered 127:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1/5:ℚ),(-1/5:ℚ),(-1/5:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(608/635:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(-128/635:ℚ),(256/635:ℚ),(-448/635:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c128:active0 128 → active1 128 → covered 128:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1/5:ℚ),(-1/5:ℚ),(-1/5:ℚ),(-1/5:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c129:active0 129 → active1 129 → covered 129:=by

  intro H0 H1
  have N:¬active0 129:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/15:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c130:active0 130 → active1 130 → covered 130:=by

  intro H0 H1
  have N:¬active0 130:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/5:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c131:active0 131 → active1 131 → covered 131:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1/3:ℚ),(-1/3:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(152/127:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(-32/127:ℚ),(64/127:ℚ),(-112/127:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c132:active0 132 → active1 132 → covered 132:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1/3:ℚ),(-1/3:ℚ),(-1:ℚ),(-1/3:ℚ)] (a.val,b.val,c.val)=(152/381:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(-32/381:ℚ),(64/381:ℚ),(-112/381:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c133:active0 133 → active1 133 → covered 133:=by

  intro H0 H1
  have N:¬active0 133:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/9:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c134:active0 134 → active1 134 → covered 134:=by

  intro H0 H1
  have N:¬active0 134:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c135:active0 135 → active1 135 → covered 135:=by

  intro _ _
  refine ⟨4,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c136:active0 136 → active1 136 → covered 136:=by

  intro H0 H1
  have N:¬active0 136:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c137:active0 137 → active1 137 → covered 137:=by

  intro H0 H1
  have N:¬active0 137:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c138:active0 138 → active1 138 → covered 138:=by

  intro H0 H1
  have N:¬active0 138:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c139:active0 139 → active1 139 → covered 139:=by

  intro _ _
  refine ⟨4,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(1:ℚ),(1/3:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2
