import MathProofs.SequentialObsCacheN16W40Panel00
import MathProofs.SequentialObsCacheN16W40Panel01
import MathProofs.SequentialObsCacheN16W40Panel02
import MathProofs.SequentialObsCacheN16W40Panel03
import MathProofs.SequentialObsCacheN16W40Panel04
import MathProofs.SequentialObsCacheN16W40Panel05
import MathProofs.SequentialObsCacheN16W40Panel06
import MathProofs.SequentialObsCacheN16W40Panel07
import MathProofs.SequentialObsCacheN16W40Panel08
import MathProofs.SequentialObsCacheN16W40Panel09
import MathProofs.SequentialObsCacheN16W40Panel10
import MathProofs.SequentialObsCacheN16W40Panel11
import MathProofs.SequentialObsCacheN16W40Panel12
import MathProofs.SequentialObsCacheN16W40Panel13
import MathProofs.SequentialObsCacheN16W40Panel14
import MathProofs.SequentialObsCacheN16W40Panel15

namespace MathProofs.SequentialRobustLearning.ObsCacheN16W40
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
def panels : Array (Fin 10 → Bool → ShiftObsCachedW40) := #[Panel00.cache,Panel01.cache,Panel02.cache,Panel03.cache,Panel04.cache,Panel05.cache,Panel06.cache,Panel07.cache,Panel08.cache,Panel09.cache,Panel10.cache,Panel11.cache,Panel12.cache,Panel13.cache,Panel14.cache,Panel15.cache]
def table (q : QNode 16) : ShiftObsCachedW40 :=
  (panels[q.1.val]?.getD (fun _ _ ↦ ⟨integer 0,integer 0,integer 0⟩)) q.2.1 q.2.2

theorem all_cached (q : QNode 16) : shiftObsCachedAtW40 16 q = some (table q) := by
  rcases q with ⟨p,k,t⟩
  fin_cases p
  · exact Panel00.panel_checked k t
  · exact Panel01.panel_checked k t
  · exact Panel02.panel_checked k t
  · exact Panel03.panel_checked k t
  · exact Panel04.panel_checked k t
  · exact Panel05.panel_checked k t
  · exact Panel06.panel_checked k t
  · exact Panel07.panel_checked k t
  · exact Panel08.panel_checked k t
  · exact Panel09.panel_checked k t
  · exact Panel10.panel_checked k t
  · exact Panel11.panel_checked k t
  · exact Panel12.panel_checked k t
  · exact Panel13.panel_checked k t
  · exact Panel14.panel_checked k t
  · exact Panel15.panel_checked k t
#print axioms all_cached
end MathProofs.SequentialRobustLearning.ObsCacheN16W40
