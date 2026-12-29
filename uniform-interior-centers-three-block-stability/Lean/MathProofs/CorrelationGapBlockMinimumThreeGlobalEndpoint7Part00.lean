import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint7Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP7

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c000:active0 0 → active1 0 → covered 0:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-118/53:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(215/53:ℚ),(-243/53:ℚ),(81/53:ℚ),(112/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c001:active0 1 → active1 1 → covered 1:=by

  intro H0 H1
  have N:¬active0 1:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c002:active0 2 → active1 2 → covered 2:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-413/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(991/424:ℚ),(-1701/848:ℚ),(567/848:ℚ),(49/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c003:active0 3 → active1 3 → covered 3:=by

  intro H0 H1
  have N:¬active0 3:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c004:active0 4 → active1 4 → covered 4:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/2:ℚ),(1/2:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-2183/1696:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(4693/1696:ℚ),(-8991/3392:ℚ),(2997/3392:ℚ),(259/212:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c005:active0 5 → active1 5 → covered 5:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/2:ℚ),(1/2:ℚ),(-1/2:ℚ)] (a.val,b.val,c.val)=(-1121/1696:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(3235/1696:ℚ),(-4617/3392:ℚ),(1539/3392:ℚ),(133/212:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c006:active0 6 → active1 6 → covered 6:=by

  intro H0 H1
  have N:¬active0 6:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/4:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c007:active0 7 → active1 7 → covered 7:=by

  intro H0 H1
  have N:¬active0 7:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/12:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c008:active0 8 → active1 8 → covered 8:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/3:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-413/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(991/424:ℚ),(-1701/848:ℚ),(567/848:ℚ),(49/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c009:active0 9 → active1 9 → covered 9:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(-1:ℚ),(-1:ℚ),(-1/3:ℚ),(1:ℚ),(-1/3:ℚ)] (a.val,b.val,c.val)=(-59/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(505/424:ℚ),(-243/848:ℚ),(81/848:ℚ),(7/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c010:active0 10 → active1 10 → covered 10:=by

  intro H0 H1
  have N:¬active0 10:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/9:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c011:active0 11 → active1 11 → covered 11:=by

  intro H0 H1
  have N:¬active0 11:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c012:active0 12 → active1 12 → covered 12:=by

  intro H0 H1
  have N:¬active0 12:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c013:active0 13 → active1 13 → covered 13:=by

  intro H0 H1
  have N:¬active0 13:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c014:active0 14 → active1 14 → covered 14:=by

  intro H0 H1
  have N:¬active0 14:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c015:active0 15 → active1 15 → covered 15:=by

  intro H0 H1
  have N:¬active0 15:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(2/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c016:active0 16 → active1 16 → covered 16:=by

  intro H0 H1
  have N:¬active0 16:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c017:active0 17 → active1 17 → covered 17:=by

  intro H0 H1
  have N:¬active0 17:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/9:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c018:active0 18 → active1 18 → covered 18:=by

  intro H0 H1
  have N:¬active0 18:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/9:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c019:active0 19 → active1 19 → covered 19:=by

  intro H0 H1
  have N:¬active0 19:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP7
