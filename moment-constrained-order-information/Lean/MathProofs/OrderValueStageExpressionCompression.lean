import MathProofs.OrderValueFourOfferCompression

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Finite expressions built from stopping stages and arithmetic.
This covers finite backward-induction formulas including averaging over
a random order. More general nonlinear combining functions can be
handled with the same argument. -/
inductive StageExpr (n : ℕ) where
  | val : ℝ → StageExpr n
  | call : Fin n → StageExpr n → StageExpr n
  | add : StageExpr n → StageExpr n → StageExpr n
  | scale : ℝ → StageExpr n → StageExpr n

namespace StageExpr

def eval {n : ℕ} (F : Fin n→ℝ→ℝ) : StageExpr n→ℝ
  | .val x => x
  | .call i e => F i (eval F e)
  | .add e f => eval F e+eval F f
  | .scale c e => c*eval F e

def panel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) : StageExpr n→List ℝ
  | .val _ => []
  | .call j e => (if i=j then [eval F e] else []) ++ panel F i e
  | .add e f => panel F i e++panel F i f
  | .scale _ e => panel F i e

def forestPanel {n : ℕ} (F : Fin n→ℝ→ℝ) (i : Fin n) (es : List (StageExpr n)) : List ℝ :=
  es.flatMap (panel F i)

/-- Equality at every original subexpression cutoff implies equality of
the entire expression, even though its inner stage evaluations also change. -/
theorem eval_eq_of_panel {n : ℕ} (F G : Fin n→ℝ→ℝ) (e : StageExpr n)
    (h : ∀ i t, t∈panel F i e → G i t=F i t) :
    eval G e=eval F e := by
  induction e with
  | val x => rfl
  | call j e ih =>
    simp only [eval]
    rw [ih (fun i t ht => h i t (by simp [panel,ht]))]
    exact h j _ (by simp [panel])
  | add e d he hd =>
    simp only [eval]
    rw [he (fun i t ht => h i t (by simp [panel,ht])),
      hd (fun i t ht => h i t (by simp [panel,ht]))]
  | scale c e he =>
    simp only [eval]
    rw [he (fun i t ht => h i t (by simpa only [panel] using ht))]

theorem forest_eval_eq {n : ℕ} (F G : Fin n→ℝ→ℝ) (es : List (StageExpr n))
    (h : ∀ i t, t∈forestPanel F i es → G i t=F i t) :
    ∀ e∈es, eval G e=eval F e := by
  intro e he
  apply eval_eq_of_panel F G e
  intro i t ht
  apply h i t
  exact List.mem_flatMap.2 ⟨e,he,ht⟩

end StageExpr

/-- Simultaneous compression for an arbitrary finite collection of stage
expressions. Each offer needs at most one support point beyond the
number of times its stage is evaluated in the original forest. -/
theorem integral_forest_exact_linear_compression {n : ℕ}
    (Ω : Fin n→Type*) [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (X : ∀ i, Ω i→ℝ)
    (hx : ∀ i, Measurable (X i)) (ix : ∀ i, Integrable (X i) (P i))
    (px : ∀ i, ∀ᵐ x ∂P i, 0≤X i x) (es : List (StageExpr n)) :
    let F (i : Fin n) := integralStage (P i) (X i)
    let k (i : Fin n) := (StageExpr.forestPanel F i es).length
    ∃ Y : (i : Fin n)→Law (k i+1),
      (∀ i, mu (Y i)=F i 0) ∧
      (∀ e∈es, StageExpr.eval (fun i => stop (Y i)) e=StageExpr.eval F e) := by
  dsimp only
  let F (i : Fin n) := integralStage (P i) (X i)
  let t (i : Fin n) := StageExpr.forestPanel F i es
  choose Y M H using fun i => integral_stage_exact_linear_panel_ae (P i) (X i)
    (hx i) (ix i) (px i) (fun j : Fin (t i).length => (t i).get j)
  refine ⟨Y,M,?_⟩
  apply StageExpr.forest_eval_eq F (fun i => stop (Y i)) es
  intro i u hu
  obtain ⟨j,hj⟩ := List.mem_iff_get.1 hu
  rw [←hj]
  exact H i j

#print axioms StageExpr.eval_eq_of_panel
#print axioms StageExpr.forest_eval_eq
#print axioms integral_forest_exact_linear_compression

end
end OrderValue
