import MathProofs.DecisionNoisyFeedbackWheelBasic
namespace NoisyWheel
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def template (t:Fin 3):Fin 6→Fin 4 :=
  if t=0 then encoder 0 1 0 1 2 3 else if t=1 then encoder 0 1 2 0 2 3 else encoder 0 1 3 0 3 2

def action (t:Fin 3) (i:Fin 10):Fin 2×Fin 4 :=
  if t=0 then ![(0,2),(0,3),(0,2),(0,3),(1,3),(0,2),(1,2),(0,2),(1,2),(0,2)] i
  else if t=1 then ![(0,2),(0,3),(1,3),(1,2),(1,3),(0,2),(1,2),(0,2),(0,2),(0,2)] i
  else ![(0,2),(1,2),(0,3),(0,2),(0,3),(1,2),(0,3),(0,3),(1,2),(0,3)] i

-- The two directions of the cyclic action on the five rim vertices.
def shift (r:Fin 5) (s:Fin 2) (x:Fin 6):Fin 6 :=
  if x.val=5 then 5 else ⟨(if s=0 then x.val+r.val else r.val+5-x.val)%5,by omega⟩
def shiftedEdge (r:Fin 5) (s:Fin 2) (i:Fin 10):Fin 10 :=
  if i.val<5 then ⟨(if s=0 then i.val+r.val else r.val+9-i.val)%5,by omega⟩
  else ⟨5+(if s=0 then i.val-5+r.val else r.val+10-i.val)%5,by omega⟩
def flipAction (d:Fin 4):Fin 4 := if d=0 then 1 else if d=1 then 0 else if d=2 then 3 else 2
def shiftedAction (t:Fin 3) (r:Fin 5) (s:Fin 2) (i:Fin 10):Fin 2×Fin 4 :=
  let a:=action t (shiftedEdge r s i)
  (a.1,if s=1 ∧ i.val<5 then flipAction a.2 else a.2)
def shiftedEncoder (t:Fin 3) (r:Fin 5) (s:Fin 2) (x:Fin 6):Fin 4 :=
  template t (shift r s x)
def shiftedOutcome (t:Fin 3) (r:Fin 5) (s:Fin 2) (i:Fin 10):ℕ×ℕ :=
  pairOutcome (shiftedEncoder t r s (left i)) (shiftedEncoder t r s (right i))
    (shiftedAction t r s i).1 (shiftedAction t r s i).2
def seedWeight (t:Fin 3):ℕ := if t=0 then 16 else if t=1 then 21 else 27
def aggregate (i:Fin 10) (j:Fin 2):ℕ :=
  ∑ t:Fin 3,∑ r:Fin 5,∑ s:Fin 2, seedWeight t*
    (if j=0 then (shiftedOutcome t r s i).1 else (shiftedOutcome t r s i).2)
def balancedAggregate (i:Fin 10):ℕ :=
  ∑ r:Fin 5,∑ s:Fin 2, ((shiftedOutcome 0 r s i).1+(shiftedOutcome 0 r s i).2)

theorem all_incidence_exact : ∀ (i:Fin 10) (j:Fin 2), aggregate i j=5806 := by decide
theorem all_edge_exact : ∀ i:Fin 10,balancedAggregate i=182 := by decide
theorem total_seed : (∑ t:Fin 3,∑ _r:Fin 5,∑ _s:Fin 2,seedWeight t)=640 := by decide

#print axioms all_incidence_exact
#print axioms all_edge_exact
#print axioms total_seed


end NoisyWheel
