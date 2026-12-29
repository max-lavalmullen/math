import MathProofs.CorrelationGapBlockMinimumThreeGlobal2

import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroups

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP3

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

abbrev K:Fin 151 → ℚ:=S2.newK
abbrev D:Fin 151 → Fin 4 → ℚ:=S2.newDual

def S:Fin 1 → Finset Triple:=![{(0,0,0),(0,0,1),(0,1,1),(0,1,2),(0,2,2),(0,2,3),(0,3,3),(1,1,1)}]

abbrev active0 (i:Fin 151):Prop:=faceActive K D (1/2:ℚ) (4/3:ℚ) i
abbrev active1 (i:Fin 151):Prop:=faceActive K D (1/2:ℚ) (4/3:ℚ) i

def covered (i:Fin 151):Prop:=∃f:Fin 1,∀a b c:Fin 4,a ≤ b → b ≤ c → faceTight K D i (a.val,b.val,c.val) → (a.val,b.val,c.val)∈S f

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP3
