import MathProofs.OrderValueFourBernoulli.BernVertexProgramDefs
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
theorem bernRExpr_eval (v : Fin 4→ℝ) : bernRExpr.eval v (fun _=>none)=r4F (eq4BernW (v 0)) (eq4BernW (v 1)) (eq4BernW (v 2)) (eq4BernW (v 3)) := by rfl
#print axioms bernRExpr_eval
end
end OrderValue
