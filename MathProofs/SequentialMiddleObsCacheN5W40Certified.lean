import MathProofs.SequentialMiddleObsCacheN5W40Panel00
import MathProofs.SequentialMiddleObsCacheN5W40Panel01
import MathProofs.SequentialMiddleObsCacheN5W40Panel02
import MathProofs.SequentialMiddleObsCacheN5W40Panel03
import MathProofs.SequentialMiddleObsCacheN5W40Panel04

namespace MathProofs.SequentialRobustLearning.MiddleObsCacheN5W40
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
def panels : Array (Fin 10 → Bool → ShiftObsCachedW40) := #[Panel00.cache,Panel01.cache,Panel02.cache,Panel03.cache,Panel04.cache]
def table (q : QNode 5) : ShiftObsCachedW40 :=
  (panels[q.1.val]?.getD (fun _ _ ↦ ⟨integer 0,integer 0,integer 0⟩)) q.2.1 q.2.2

theorem all_cached (q : QNode 5) : middleObsCachedAtW48 5 q = some (table q) := by
  rcases q with ⟨p,k,t⟩
  fin_cases p
  · exact Panel00.panel_checked k t
  · exact Panel01.panel_checked k t
  · exact Panel02.panel_checked k t
  · exact Panel03.panel_checked k t
  · exact Panel04.panel_checked k t
#print axioms all_cached
end MathProofs.SequentialRobustLearning.MiddleObsCacheN5W40
