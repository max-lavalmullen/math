import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint2Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c080:active0 80 → active1 80 → covered 80:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/7:ℚ),(-1/7:ℚ),(1/7:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(40/49:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(31/49:ℚ),(0:ℚ),(18/49:ℚ),(-34/49:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c081:active0 81 → active1 81 → covered 81:=by

  intro H0 H1
  have N:¬active0 81:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/21:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c082:active0 82 → active1 82 → covered 82:=by

  intro H0 H1
  have N:¬active0 82:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/7:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c083:active0 83 → active1 83 → covered 83:=by

  intro H0 H1
  have N:¬active0 83:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/7:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c084:active0 84 → active1 84 → covered 84:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/5:ℚ),(1/5:ℚ),(-1/5:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(48/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(109/205:ℚ),(0:ℚ),(96/205:ℚ),(-192/205:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c085:active0 85 → active1 85 → covered 85:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/5:ℚ),(1/5:ℚ),(-1/5:ℚ),(-1:ℚ),(-1/5:ℚ)] (a.val,b.val,c.val)=(16/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(173/205:ℚ),(0:ℚ),(32/205:ℚ),(-64/205:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c086:active0 86 → active1 86 → covered 86:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/5:ℚ),(1/5:ℚ),(-1/5:ℚ),(-1:ℚ),(1/5:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c087:active0 87 → active1 87 → covered 87:=by

  intro H0 H1
  have N:¬active0 87:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(4/15:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c088:active0 88 → active1 88 → covered 88:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(-1/2:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(306/127:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1/2:ℚ),(-31/127:ℚ),(251/254:ℚ),(-471/254:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c089:active0 89 → active1 89 → covered 89:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(-1/2:ℚ),(-1:ℚ),(-1:ℚ),(-1/2:ℚ)] (a.val,b.val,c.val)=(230/127:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1/2:ℚ),(-15/127:ℚ),(187/254:ℚ),(-359/254:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c090:active0 90 → active1 90 → covered 90:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(-1/2:ℚ),(-1:ℚ),(-1:ℚ),(1/2:ℚ)] (a.val,b.val,c.val)=(30/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(29/41:ℚ),(0:ℚ),(12/41:ℚ),(-24/41:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c091:active0 91 → active1 91 → covered 91:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(-1/2:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(2:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1/2:ℚ),(0:ℚ),(1/2:ℚ),(-1:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(0,3,3),(1,1,1)}:Finset Triple)
  decide +kernel

theorem c092:active0 92 → active1 92 → covered 92:=by

  intro _ _
  refine ⟨2,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1/2:ℚ),(1:ℚ),(1/2:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(0:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,1),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c093:active0 93 → active1 93 → covered 93:=by

  intro H0 H1
  have N:¬active0 93:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/6:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c094:active0 94 → active1 94 → covered 94:=by

  intro H0 H1
  have N:¬active0 94:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/2:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c095:active0 95 → active1 95 → covered 95:=by

  intro H0 H1
  have N:¬active0 95:=by
    change ¬((0:ℚ)*(11/24:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(1:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c096:active0 96 → active1 96 → covered 96:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(3/5:ℚ),(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(1528/635:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3/5:ℚ),(-188/635:ℚ),(126/127:ℚ),(-1166/635:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c097:active0 97 → active1 97 → covered 97:=by

  intro _ _
  refine ⟨3,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(3/5:ℚ),(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(-3/5:ℚ)] (a.val,b.val,c.val)=(1224/635:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3/5:ℚ),(-124/635:ℚ),(502/635:ℚ),(-942/635:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c098:active0 98 → active1 98 → covered 98:=by

  intro _ _
  refine ⟨1,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(3/5:ℚ),(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(3/5:ℚ)] (a.val,b.val,c.val)=(24/41:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(157/205:ℚ),(0:ℚ),(48/205:ℚ),(-96/205:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,2),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c099:active0 99 → active1 99 → covered 99:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(3/5:ℚ),(-3/5:ℚ),(-1:ℚ),(-3/5:ℚ),(1:ℚ)] (a.val,b.val,c.val)=(8/5:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3/5:ℚ),(0:ℚ),(2/5:ℚ),(-4/5:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(0,3,3),(1,1,1)}:Finset Triple)
  decide +kernel

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP2
