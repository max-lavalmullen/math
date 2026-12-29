import MathProofs.CorrelationGapBlockMinimumThreeGlobalEndpoint7Core

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP7

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

theorem c100:active0 100 → active1 100 → covered 100:=by

  intro H0 H1
  have N:¬active0 100:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/15:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c101:active0 101 → active1 101 → covered 101:=by

  intro H0 H1
  have N:¬active0 101:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/5:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c102:active0 102 → active1 102 → covered 102:=by

  intro H0 H1
  have N:¬active0 102:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(3/5:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c103:active0 103 → active1 103 → covered 103:=by

  intro H0 H1
  have N:¬active0 103:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(11/15:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c104:active0 104 → active1 104 → covered 104:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-413/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(991/424:ℚ),(-1701/848:ℚ),(567/848:ℚ),(49/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c105:active0 105 → active1 105 → covered 105:=by

  intro H0 H1
  have N:¬active0 105:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c106:active0 106 → active1 106 → covered 106:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(-1:ℚ),(-1:ℚ),(1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-413/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(991/424:ℚ),(-1701/848:ℚ),(567/848:ℚ),(49/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c107:active0 107 → active1 107 → covered 107:=by

  intro H0 H1
  have N:¬active0 107:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c108:active0 108 → active1 108 → covered 108:=by

  intro H0 H1
  have N:¬active0 108:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c109:active0 109 → active1 109 → covered 109:=by

  intro H0 H1
  have N:¬active0 109:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c110:active0 110 → active1 110 → covered 110:=by

  intro H0 H1
  have N:¬active0 110:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1/3:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c111:active0 111 → active1 111 → covered 111:=by

  intro H0 H1
  have N:¬active0 111:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(1:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c112:active0 112 → active1 112 → covered 112:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(-1/2:ℚ),(-1:ℚ),(-1/2:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-413/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(991/424:ℚ),(-1701/848:ℚ),(567/848:ℚ),(49/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c113:active0 113 → active1 113 → covered 113:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(-1/2:ℚ),(-1:ℚ),(-1/2:ℚ),(-1/2:ℚ)] (a.val,b.val,c.val)=(-295/848:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(1253/848:ℚ),(-1215/1696:ℚ),(405/1696:ℚ),(35/106:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c114:active0 114 → active1 114 → covered 114:=by

  intro H0 H1
  have N:¬active0 114:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-1/6:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c115:active0 115 → active1 115 → covered 115:=by

  intro H0 H1
  have N:¬active0 115:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c116:active0 116 → active1 116 → covered 116:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(-1/3:ℚ),(-1:ℚ),(-1:ℚ),(-1:ℚ)] (a.val,b.val,c.val)=(-413/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(991/424:ℚ),(-1701/848:ℚ),(567/848:ℚ),(49/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c117:active0 117 → active1 117 → covered 117:=by

  intro _ _
  refine ⟨0,?_⟩
  change ∀a b c:Fin 4,a ≤ b → b ≤ c → rewardQ roots ![(1:ℚ),(-1/3:ℚ),(-1:ℚ),(-1:ℚ),(-1/3:ℚ)] (a.val,b.val,c.val)=(-59/424:ℚ)*(a.val:ℚ)*b.val*c.val+(∑i,![(505/424:ℚ),(-243/848:ℚ),(81/848:ℚ),(7/53:ℚ)] i*featureQ (a.val,b.val,c.val) i) → (a.val,b.val,c.val)∈({(0,0,1),(0,0,2),(1,1,1),(1,1,2),(3,3,3)}:Finset Triple)
  decide +kernel

theorem c118:active0 118 → active1 118 → covered 118:=by

  intro H0 H1
  have N:¬active0 118:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(-2/9:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

theorem c119:active0 119 → active1 119 → covered 119:=by

  intro H0 H1
  have N:¬active0 119:=by
    change ¬((0:ℚ)*(47/27:ℚ)+(∑i,![(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)] i*(![1,3,5,3]:Fin 4 → ℚ) i)=(0:ℚ)+(38/27:ℚ))
    decide +kernel
  exact (N H0).elim

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP7
