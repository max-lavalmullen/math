import MathProofs.OrderValueFourBernoulli.BernVertexProgramDefs
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def bernPolicy (m : Nat) (k : Nat) : Bool := m.testBit k

def bernStageChoiceQ (s t : ℚ) (policy : Option Bool) : ℚ :=
 match policy with
 | none => max t (1+(1-s)*t)
 | some false => t
 | some true => 1+(1-s)*t

def BernExpr.evalQ (v : Fin 4→ℚ) (policy : Nat→Option Bool) : BernExpr → ℚ
 | .zero => 0
 | .add a b => a.evalQ v policy+b.evalQ v policy
 | .divN a d => a.evalQ v policy/((d+1:Nat):ℚ)
 | .stage i k a => bernStageChoiceQ (v i) (a.evalQ v policy) (policy k)

theorem bernStageChoiceQ_cast (s t : ℚ) (b : Option Bool) :
 ((bernStageChoiceQ s t b : ℚ):ℝ)=bernStageChoice (s:ℝ) (t:ℝ) b := by
  cases b with
  | none =>
    unfold bernStageChoiceQ bernStageChoice
    rcases le_total t (1+(1-s)*t) with h|h
    · rw [max_eq_right h,max_eq_right (by exact_mod_cast h)]; push_cast; ring
    · rw [max_eq_left h,max_eq_left (by exact_mod_cast h)]
  | some b => cases b <;> simp [bernStageChoiceQ,bernStageChoice] <;> push_cast <;> ring

theorem BernExpr.evalQ_cast (T : BernExpr) (v : Fin 4→ℚ) (P : Nat→Option Bool) :
 ((T.evalQ v P : ℚ):ℝ)=T.eval (fun i=>(v i:ℝ)) P := by
  induction T with
  | zero => simp [BernExpr.evalQ,BernExpr.eval]
  | add a b ha hb => simp [BernExpr.evalQ,BernExpr.eval,ha,hb]
  | divN a d ha => simp [BernExpr.evalQ,BernExpr.eval,ha]
  | stage i k a ha => simp only [BernExpr.evalQ,BernExpr.eval,bernStageChoiceQ_cast,ha]


#print axioms BernExpr.evalQ_cast
end
end OrderValue
