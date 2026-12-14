import MathProofs.SequentialDyadicGaussian
import MathProofs.SequentialGaussianQuadratureTransfer

/-! Every finite quadrature node and weight is generated from the already
audited rational rule. Row checking and whole-rectangle checking are separate. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev QNode (n : ℕ) := Fin n × Fin 10 × Bool

def quadNodeQ (a b : ℚ) (n : ℕ) (p : QNode n) : ℚ :=
  a + (b-a)/n*(p.1:ℕ) + (b-a)/n/2 +
    ((b-a)/n/2)*(if p.2.2 then positivePanelNodeQ p.2.1 else -positivePanelNodeQ p.2.1)

def quadWeightQ (a b : ℚ) (n : ℕ) (p : QNode n) : ℚ :=
  (b-a)/n/2 * positivePanelWeightQ p.2.1

theorem quadNodeQ_cast (a b : ℚ) (n : ℕ) (p : QNode n) :
    (quadNodeQ a b n p : ℝ) = compositeNode a b n p := by
  cases p with
  | mk j r =>
    cases r with
    | mk k t =>
      cases t <;>
        simp [quadNodeQ,compositeNode,panelPoint,panelCenter,panelStep,positivePanelNode] <;> ring

theorem quadWeightQ_cast (a b : ℚ) (n : ℕ) (p : QNode n) :
    (quadWeightQ a b n p : ℝ) = compositeWeight a b n p := by
  simp [quadWeightQ,compositeWeight,panelStep,positivePanelWeight]

def ratBox (q : ℚ) : DyadicBox := ratio q.num q.den

theorem holds_ratBox (q : ℚ) : (ratBox q).Holds (q:ℝ) := by
  have h : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  simpa only [ratBox,Int.cast_natCast,← Rat.cast_def] using holds_ratio q.num q.den h

abbrev TimeNode := QNode 112
abbrev ObsNode := QNode 128

def timeBox (p : TimeNode) : DyadicBox := ratBox (quadNodeQ 0 1 112 p)
def obsBox (p : ObsNode) : DyadicBox := ratBox (quadNodeQ 0 14 128 p)
def timeWeightBox (p : TimeNode) : DyadicBox := ratBox (quadWeightQ 0 1 112 p)
def obsWeightBox (p : ObsNode) : DyadicBox := ratBox (quadWeightQ 0 14 128 p)

theorem timeNode_nonnegative (p : TimeNode) : 0 ≤ compositeNode 0 1 112 p := by
  exact (panelNode_mem zero_le_one (by decide : 0 < 112) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

def evalWeightedNode (i : Fin 4) (A B W : DyadicBox) (p : TimeNode) (q : ObsNode) : Option DyadicBox :=
  (DExpr.Eval (DExpr.values A B W (timeBox p) (obsBox q)) (DExpr.appendixExpr i)).map
    (fun D ↦ (obsWeightBox q).mul D)

theorem evalWeightedNode_sound (i : Fin 4) {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (p : TimeNode) (q : ObsNode) {R : DyadicBox}
    (he : evalWeightedNode i A B W p q = some R) :
    R.Holds (compositeWeight 0 14 128 q *
      realAppendixKernel i a b w (compositeNode 0 1 112 p) (compositeNode 0 14 128 q)) := by
  let E := DExpr.Eval (DExpr.values A B W (timeBox p) (obsBox q)) (DExpr.appendixExpr i)
  have he' : E.map _ = some R := he
  cases h : E with
  | none => simp [h] at he'
  | some v =>
    have hEq : (obsWeightBox q).mul v = R := Option.some.inj (by simpa [h] using he')
    rw [← hEq]
    have ht : (timeBox p).Holds (compositeNode 0 1 112 p) := by
      simpa [timeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 112 p)
    have hz : (obsBox q).Holds (compositeNode 0 14 128 q) := by
      simpa [obsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 14 128 q)
    have hp : (obsWeightBox q).Holds (compositeWeight 0 14 128 q) := by
      simpa [obsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 14 128 q)
    exact holds_mul hp (DExpr.eval_appendixExpr_sound i (timeNode_nonnegative p) ha hb hw ht hz h)

def sumBoxes {T : Type} (f : T → Option DyadicBox) : List T → Option DyadicBox
  | [] => some (integer 0)
  | x::xs => do
      let a ← f x
      let b ← sumBoxes f xs
      pure (a.add b)

theorem sumBoxes_sound {T : Type} (f : T → Option DyadicBox) (g : T → ℝ) (s : List T)
    (hf : ∀ t ∈ s, ∀ D, f t = some D → D.Holds (g t)) {R : DyadicBox} (he : sumBoxes f s = some R) :
    R.Holds ((s.map g).sum) := by
  induction s generalizing R with
  | nil =>
    have h : integer 0 = R := Option.some.inj he
    rw [← h]
    simpa using holds_integer 0
  | cons t ts ih =>
    cases h₁ : f t with
    | none => simp [sumBoxes,h₁] at he
    | some X =>
      cases h₂ : sumBoxes f ts with
      | none => simp [sumBoxes,h₁,h₂] at he
      | some Y =>
        have h : X.add Y = R := by simpa [sumBoxes,h₁,h₂] using he
        rw [←h,List.map_cons,List.sum_cons]
        exact holds_add (hf t (by simp) _ h₁) (ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)) h₂)

def evalRow (i : Fin 4) (A B W : DyadicBox) (p : TimeNode) (qs : List ObsNode) : Option DyadicBox :=
  (sumBoxes (evalWeightedNode i A B W p) qs).map (fun r ↦ (timeWeightBox p).mul r)

theorem evalRow_sound (i : Fin 4) {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (p : TimeNode) (qs : List ObsNode) {R : DyadicBox}
    (he : evalRow i A B W p qs = some R) :
    R.Holds (compositeWeight 0 1 112 p * (qs.map (fun q ↦ compositeWeight 0 14 128 q *
      realAppendixKernel i a b w (compositeNode 0 1 112 p) (compositeNode 0 14 128 q))).sum) := by
  cases h : sumBoxes (evalWeightedNode i A B W p) qs with
  | none => simp [evalRow,h] at he
  | some v =>
    have hr : (timeWeightBox p).mul v = R := by simpa [evalRow,h] using he
    rw [←hr]
    have hp : (timeWeightBox p).Holds (compositeWeight 0 1 112 p) := by
      simpa [timeWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 112 p)
    exact holds_mul hp (sumBoxes_sound _ _ qs (fun q _ _ hq ↦ evalWeightedNode_sound i ha hb hw p q hq) h)

def quadNodes (n : ℕ) : List (QNode n) :=
  (List.finRange n).product ((List.finRange 10).product [false,true])

theorem quadNodes_nodup (n : ℕ) : (quadNodes n).Nodup :=
  (List.nodup_finRange n).product ((List.nodup_finRange 10).product (by decide))

theorem quadNodes_mem (n : ℕ) (p : QNode n) : p ∈ quadNodes n := by
  rcases p with ⟨j,k,t⟩
  cases t <;> simp [quadNodes,List.mem_product]

theorem quadNodes_sum (n : ℕ) (f : QNode n → ℝ) :
    ((quadNodes n).map f).sum = ∑ p : QNode n, f p := by
  have h : (Finset.univ : Finset (QNode n)) = ⟨quadNodes n,quadNodes_nodup n⟩ := by
    ext p
    exact iff_of_true (Finset.mem_univ p) (quadNodes_mem n p)
  rw [h]
  rfl

def evalRectangle (i : Fin 4) (A B W : DyadicBox) : Option DyadicBox :=
  sumBoxes (fun p ↦ evalRow i A B W p (quadNodes 128))
    (quadNodes 112)

theorem evalRectangle_sound (i : Fin 4) {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) {R : DyadicBox}
    (he : evalRectangle i A B W = some R) : R.Holds (appendixRectRule i a b w) := by
  unfold appendixRectRule
  simp_rw [compositePanelRule_eq_sum]
  simp_rw [←quadNodes_sum]
  exact sumBoxes_sound _ _ _ (fun p _ _ hp ↦ evalRow_sound i ha hb hw p _ hp) he

#print axioms evalWeightedNode_sound
#print axioms evalRow_sound
#print axioms evalRectangle_sound
end MathProofs.SequentialRobustLearning
