import MathProofs.CorrelationGapBlockMinimumThreeGlobal3

import MathProofs.CorrelationGapBlockMinimumThreeGlobalGroups

namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP4

open MathProofs.CorrelationGapBlock

open Finset hiding expect

noncomputable section

set_option maxHeartbeats 0

set_option maxRecDepth 100000

abbrev K:Fin 151 → ℚ:=S3.newK
abbrev D:Fin 151 → Fin 4 → ℚ:=S3.newDual

def S:Fin 4 → Finset Triple:=![{(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,1),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)},{(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(0,3,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)},{(0,0,0),(0,0,1),(0,1,2),(0,2,3),(0,3,3),(1,1,2)},{(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,2),(0,1,3),(0,2,3),(1,1,2),(1,1,3),(1,2,2),(1,2,3),(1,3,3),(2,2,2),(2,2,3),(2,3,3),(3,3,3)}]

abbrev active0 (i:Fin 151):Prop:=faceActive K D (3/5:ℚ) (4/3:ℚ) i
abbrev active1 (i:Fin 151):Prop:=faceActive K D (3/5:ℚ) (4/3:ℚ) i

def covered (i:Fin 151):Prop:=∃f:Fin 4,∀a b c:Fin 4,a ≤ b → b ≤ c → faceTight K D i (a.val,b.val,c.val) → (a.val,b.val,c.val)∈S f

end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.EP4
