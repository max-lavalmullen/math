import MathProofs.SequentialDyadicFactoredKernel
import MathProofs.SequentialDyadicLookup
import MathProofs.SequentialDyadicFull

/-! The fast path uses only previously verified values of the exponentials.
Soundness is independent of the method used to generate or save those values. -/
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

structure AppendixLookup where
  positiveA : GridExpLookup
  negativeA : GridExpLookup
  positiveB : GridExpLookup
  negativeB : GridExpLookup
  timeA : TimeNode → DyadicBox
  obsZ : ObsNode → DyadicBox
  timeB : TimeNode → DyadicBox

noncomputable def quadTime (p : TimeNode) := compositeNode 0 1 112 p
noncomputable def quadObs (q : ObsNode) := compositeNode 0 14 128 q

def AppendixLookup.Valid (E : AppendixLookup) (a b : ℝ) : Prop :=
  E.positiveA.Valid a ∧ E.negativeA.Valid (-a) ∧ E.positiveB.Valid b ∧ E.negativeB.Valid (-b) ∧
  (∀ p, (E.timeA p).Holds (Real.exp (-(a*quadTime p)^2/2))) ∧
  (∀ q, (E.obsZ q).Holds (phi (quadObs q))) ∧
  (∀ p, (E.timeB p).Holds (Real.exp (b^2*(quadTime p)^2/2)))

def AppendixLookup.inputs (E : AppendixLookup) (A B W : DyadicBox) (p : TimeNode) (q : ObsNode) :=
  DExpr.phaseValues (DExpr.values A B W (timeBox p) (obsBox q))
    (E.positiveA.eval p q) (E.negativeA.eval p q) (E.positiveB.eval p q) (E.negativeB.eval p q)
    (E.timeA p) (E.obsZ q) (E.timeB p)

theorem AppendixLookup.inputs_sound {E : AppendixLookup} {A B W : DyadicBox} {a b w : ℝ}
    (hc : E.Valid a b) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (p : TimeNode) (q : ObsNode) (i : ℕ) :
    (E.inputs A B W p q i).Holds (DExpr.exactPhaseValues a b w (quadTime p) (quadObs q) i) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc
  have hU : (timeBox p).Holds (quadTime p) := by
    simpa [quadTime,timeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 112 p)
  have hZ : (obsBox q).Holds (quadObs q) := by
    simpa [quadObs,obsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 14 128 q)
  have hnA : (E.negativeA.eval p q).Holds (Real.exp (-(a*quadTime p*quadObs q))) := by
    simpa [quadTime,quadObs,neg_mul] using GridExpLookup.eval_sound h₂ p q
  have hnB : (E.negativeB.eval p q).Holds (Real.exp (-(b*quadTime p*quadObs q))) := by
    simpa [quadTime,quadObs,neg_mul] using GridExpLookup.eval_sound h₄ p q
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
  · exact ha
  · exact hb
  · exact hw
  · exact hU
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hZ
  · exact hZ
  · exact GridExpLookup.eval_sound h₁ p q
  · exact hnA
  · exact GridExpLookup.eval_sound h₃ p q
  · exact hnB
  · exact h₅ p
  · exact h₆ q
  · exact h₇ p
  · exact hZ

def evalCachedWeightedNode (E : AppendixLookup) (i : Fin 4) (A B W : DyadicBox)
    (p : TimeNode) (q : ObsNode) : Option DyadicBox :=
  (DExpr.Eval (E.inputs A B W p q) (DExpr.appendixFactoredExpr i)).map (fun D ↦ (obsWeightBox q).mul D)

theorem evalCachedWeightedNode_sound {E : AppendixLookup} {A B W : DyadicBox} {a b w : ℝ}
    (hc : E.Valid a b) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (i : Fin 4)
    (p : TimeNode) (q : ObsNode) {R : DyadicBox}
    (he : evalCachedWeightedNode E i A B W p q = some R) :
    R.Holds (compositeWeight 0 14 128 q * realAppendixKernel i a b w (quadTime p) (quadObs q)) := by
  cases h : DExpr.Eval (E.inputs A B W p q) (DExpr.appendixFactoredExpr i) with
  | none => simp [evalCachedWeightedNode,h] at he
  | some D =>
    have hr : (obsWeightBox q).mul D = R := by simpa [evalCachedWeightedNode,h] using he
    rw [←hr]
    have hW : (obsWeightBox q).Holds (compositeWeight 0 14 128 q) := by
      simpa [obsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 14 128 q)
    exact holds_mul hW (DExpr.eval_appendixFactoredExpr_sound i (timeNode_nonnegative p)
      (E.inputs_sound hc ha hb hw p q) h)

def evalCachedRow (E : AppendixLookup) (i : Fin 4) (A B W : DyadicBox)
    (p : TimeNode) (qs : List ObsNode) : Option DyadicBox :=
  (sumBoxes (evalCachedWeightedNode E i A B W p) qs).map (fun D ↦ (timeWeightBox p).mul D)

theorem evalCachedRow_sound {E : AppendixLookup} {A B W : DyadicBox} {a b w : ℝ}
    (hc : E.Valid a b) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (i : Fin 4)
    (p : TimeNode) (qs : List ObsNode) {R : DyadicBox} (he : evalCachedRow E i A B W p qs = some R) :
    R.Holds (compositeWeight 0 1 112 p * (qs.map (fun q ↦ compositeWeight 0 14 128 q *
      realAppendixKernel i a b w (quadTime p) (quadObs q))).sum) := by
  cases h : sumBoxes (evalCachedWeightedNode E i A B W p) qs with
  | none => simp [evalCachedRow,h] at he
  | some D =>
    have hr : (timeWeightBox p).mul D = R := by simpa [evalCachedRow,h] using he
    rw [←hr]
    have hW : (timeWeightBox p).Holds (compositeWeight 0 1 112 p) := by
      simpa [timeWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 112 p)
    exact holds_mul hW (sumBoxes_sound _ _ qs
      (fun q _ _ hq ↦ evalCachedWeightedNode_sound hc ha hb hw i p q hq) h)

def evalCachedRectangle (E : AppendixLookup) (i : Fin 4) (A B W : DyadicBox) : Option DyadicBox :=
  sumBoxes (fun p ↦ evalCachedRow E i A B W p (quadNodes 128)) (quadNodes 112)

theorem evalCachedRectangle_sound {E : AppendixLookup} {A B W : DyadicBox} {a b w : ℝ}
    (hc : E.Valid a b) (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (i : Fin 4)
    {R : DyadicBox} (he : evalCachedRectangle E i A B W = some R) :
    R.Holds (appendixRectRule i a b w) := by
  unfold appendixRectRule
  simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  exact sumBoxes_sound _ _ _ (fun p _ _ hp ↦ evalCachedRow_sound hc ha hb hw i p _ hp) he

#print axioms AppendixLookup.inputs_sound
#print axioms evalCachedRectangle_sound
end MathProofs.SequentialRobustLearning
