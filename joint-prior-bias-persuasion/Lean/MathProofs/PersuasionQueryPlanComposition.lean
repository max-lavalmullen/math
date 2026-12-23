import MathProofs.PersuasionTemplateBudget

/-! Compose the actual receiver-label queries used by a single template.
Bisection uses equality with the desired action, and a vertex test really
asks every listed rational vertex before accepting it. -/
namespace JointPriorBiasPersuasion
universe uq uy uz ur us
namespace QueryPlan
variable {Q : Type uq} {Y : Type uy} {Z : Type uz} {R : Type ur} {U : Type us}

def mapResult (f : R → U) {n : ℕ} : QueryPlan Q Y R n → QueryPlan Q Y U n
  | .done r => .done (f r)
  | .ask q next => .ask q (fun a ↦ mapResult f (next a))

def interpretReplies (f : Q → Z → Y) {n : ℕ} : QueryPlan Q Y R n → QueryPlan Q Z R n
  | .done r => .done r
  | .ask q next => .ask q (fun a ↦ interpretReplies f (next (f q a)))

theorem eval_mapResult (respond : Q → Y) (f : R → U) {n : ℕ} (p : QueryPlan Q Y R n) :
    eval respond (mapResult f p)=f (eval respond p) := by
  induction p with
  | done => rfl
  | ask q next ih => exact ih (respond q)

theorem eval_interpretReplies (respond : Q → Z) (f : Q → Z → Y) {n : ℕ} (p : QueryPlan Q Y R n) :
    eval respond (interpretReplies f p)=eval (fun q ↦ f q (respond q)) p := by
  induction p with
  | done => rfl
  | ask q next ih => exact ih (f q (respond q))

def askList (Q : Type uq) (Y : Type uy) : (points : List Q) → QueryPlan Q Y (List Y) points.length
  | [] => .done []
  | q::qs => .ask q (fun r ↦ mapResult (List.cons r) (askList Q Y qs))

theorem eval_askList (respond : Q → Y) (points : List Q) :
    eval respond (askList Q Y points)=points.map respond := by
  induction points with
  | nil => rfl
  | cons q qs ih =>
    simp only [askList,eval,eval_mapResult,ih,List.map_cons]

def checkVertexLabelPlan [DecidableEq Y] (a : Y) (vertices : List Q) :
    QueryPlan Q Y Bool vertices.length :=
  mapResult (fun rs ↦ rs.all fun b ↦ decide (b=a)) (askList Q Y vertices)

theorem eval_checkVertexLabelPlan [DecidableEq Y] (respond : Q → Y) (a : Y) (vertices : List Q) :
    eval respond (checkVertexLabelPlan a vertices)=true ↔
      ∀ q∈vertices, respond q=a := by
  unfold checkVertexLabelPlan
  rw [eval_mapResult,eval_askList,List.all_eq_true]
  simp

def targetedRationalBisection [DecidableEq Y] (a : Y) (query : ℚ → Q) (n : ℕ) :
    QueryPlan Q Y (ℚ × ℚ) n :=
  interpretReplies (fun _ b ↦ decide (b=a)) (rationalBisection query 0 1 n)

theorem eval_targetedRationalBisection [DecidableEq Y] (respond : Q → Y) (a : Y)
    (query : ℚ → Q) (n : ℕ) :
    eval respond (targetedRationalBisection a query n)=
      eval (fun q ↦ decide (respond q=a)) (rationalBisection query 0 1 n) := by
  unfold targetedRationalBisection
  rw [eval_interpretReplies]

#print axioms eval_askList
#print axioms eval_checkVertexLabelPlan
#print axioms eval_targetedRationalBisection

end QueryPlan
end JointPriorBiasPersuasion
