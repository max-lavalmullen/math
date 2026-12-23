import MathProofs.SequentialDyadicGridSpan
import MathProofs.SequentialDyadicZeroReplay
import MathProofs.SequentialDyadicZeroShortRect

/-! The exact optimized checker specialized to the smaller certified stencil. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev ShortTimeNode := QNode 15
abbrev ShortObsNode := QNode 14

noncomputable def shortTime (p : ShortTimeNode) := compositeNode 0 1 15 p
noncomputable def shortObs (q : ShortObsNode) := compositeNode 0 (11/2) 14 q

def shortTimeBox (p : ShortTimeNode) : DyadicBox := ratBox (quadNodeQ 0 1 15 p)
def shortObsBox (p : ShortObsNode) : DyadicBox := ratBox (quadNodeQ 0 (11/2) 14 p)
def shortTimeWeightBox (p : ShortTimeNode) : DyadicBox := ratBox (quadWeightQ 0 1 15 p)
def shortObsWeightBox (p : ShortObsNode) : DyadicBox := ratBox (quadWeightQ 0 (11/2) 14 p)

theorem shortTime_nonneg (p : ShortTimeNode) : 0 ≤ shortTime p := by
  exact (panelNode_mem zero_le_one (by decide : 0 < 15) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

def shortObsZ (q : ShortObsNode) : Option DyadicBox :=
  let X := shortObsBox q
  (expChecked (((X.mul X).neg).divInt 2)).map (fun D ↦ gaussianNormBox.mul D)

def shortTimeB (B : DyadicBox) (p : ShortTimeNode) : Option DyadicBox :=
  let X := B.mul (shortTimeBox p)
  expChecked ((X.mul X).divInt 2)

theorem shortObsZ_sound (q : ShortObsNode) {R : DyadicBox}
    (he : shortObsZ q = some R) : R.Holds (phi (shortObs q)) := by
  have hZ : (shortObsBox q).Holds (shortObs q) := by
    simpa [shortObs,shortObsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 (11/2) 14 q)
  let T := ((shortObsBox q).mul (shortObsBox q)).neg.divInt 2
  cases h : expChecked T with
  | none => have h0 : (expChecked T).map _ = some R := he; simp [h] at h0
  | some Y =>
    have h0 : (expChecked T).map _ = some R := he
    have hR : gaussianNormBox.mul Y = R := Option.some.inj (by simpa [h] using h0)
    rw [←hR]
    have hF := holds_divInt (holds_neg (holds_mul hZ hZ)) (d := 2) (by decide)
    have H := holds_mul holds_gaussianNormBox (holds_expChecked hF h)
    simpa only [Int.cast_ofNat,phi,pow_two,div_eq_mul_inv,mul_comm] using H

theorem shortTimeB_sound {B R : DyadicBox} {b : ℝ} (hb : B.Holds b) (p : ShortTimeNode)
    (he : shortTimeB B p = some R) : R.Holds (Real.exp (b^2*(shortTime p)^2/2)) := by
  have hT : (shortTimeBox p).Holds (shortTime p) := by
    simpa [shortTime,shortTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 15 p)
  have H := holds_mul hb hT
  have h := holds_divInt (holds_mul H H) (d := 2) (by decide)
  have hR := holds_expChecked h he
  convert hR using 2
  · push_cast
    ring

def shortTimeQ (B W : DyadicBox) (p : ShortTimeNode) : Option DyadicBox :=
  if 0 < W.lo then
    (shortTimeB B p).map (fun out ↦ ((integer 1).sub W |>.divPos W).mul out)
  else none

def shortTimeWeight (p : ShortTimeNode) : DyadicBox := (shortTimeWeightBox p).mul (shortTimeBox p)

def shortObsWeight (q : ShortObsNode) : Option DyadicBox :=
  (shortObsZ q).map (fun Z ↦ (shortObsWeightBox q).mul Z)

theorem shortTimeQ_sound {B W R : DyadicBox} {b w : ℝ} (hb : B.Holds b) (hw : W.Holds w) (p : ShortTimeNode)
    (he : shortTimeQ B W p = some R) : R.Holds (zeroK b w (shortTime p)) := by
  unfold shortTimeQ at he
  split at he
  next hW =>
    cases h : shortTimeB B p with
    | none => simp [h] at he
    | some D =>
      have hE : ((integer 1).sub W |>.divPos W).mul D = R := by simpa [h] using he
      rw [←hE]
      have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
      exact holds_mul (holds_divPos (holds_sub h₁ hw) hw hW) (shortTimeB_sound hb p h)
  next => simp at he

theorem shortTimeWeight_sound (p : ShortTimeNode) :
    (shortTimeWeight p).Holds (compositeWeight 0 1 15 p*shortTime p) := by
  apply holds_mul
  · simpa [shortTimeWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 15 p)
  · simpa [shortTime,shortTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 15 p)

theorem shortObsWeight_sound (q : ShortObsNode) {R : DyadicBox} (he : shortObsWeight q = some R) :
    R.Holds (compositeWeight 0 (11/2) 14 q*phi (shortObs q)) := by
  cases h : shortObsZ q with
  | none => simp [shortObsWeight,h] at he
  | some Z =>
    have hE : (shortObsWeightBox q).mul Z = R := by simpa [shortObsWeight,h] using he
    rw [←hE]
    have hW : (shortObsWeightBox q).Holds (compositeWeight 0 (11/2) 14 q) := by
      simpa [shortObsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 (11/2) 14 q)
    exact holds_mul hW (shortObsZ_sound q h)

structure ZeroShortLookup where
  phase : GridExpLookupSpan 15 14
  kInput : ShortTimeNode → DyadicBox
  timeWeight : ShortTimeNode → DyadicBox
  obsWeight : ShortObsNode → DyadicBox

def ZeroShortLookup.Valid (E : ZeroShortLookup) (b w : ℝ) : Prop :=
  E.phase.Valid (11/2) (-b) ∧ (∀ p, (E.kInput p).Holds (zeroK b w (shortTime p))) ∧
    (∀ p, (E.timeWeight p).Holds (compositeWeight 0 1 15 p*shortTime p)) ∧
    (∀ q, (E.obsWeight q).Holds (compositeWeight 0 (11/2) 14 q*phi (shortObs q)))

theorem ZeroShortLookup.valid_of_replay {E : ZeroShortLookup} {b w : ℝ} {B W : DyadicBox}
    (hb : B.Holds b) (hw : W.Holds w)
    (hp : E.phase.Valid (11/2) (-b)) (hk : ∀ p, shortTimeQ B W p = some (E.kInput p))
    (ht : ∀ p, shortTimeWeight p = E.timeWeight p)
    (hz : ∀ q, shortObsWeight q = some (E.obsWeight q)) : E.Valid b w := by
  exact ⟨hp,fun p ↦ shortTimeQ_sound hb hw p (hk p), fun p ↦ ht p ▸ shortTimeWeight_sound p,
    fun q ↦ shortObsWeight_sound q (hz q)⟩

def ZeroShortLookup.node (E : ZeroShortLookup) (p : ShortTimeNode) (q : ShortObsNode) : DyadicBox :=
  (E.obsWeight q).mul (zeroRatioSqBox (E.phase.eval p q) (E.kInput p))

theorem shortObs_nonneg (q : ShortObsNode) : 0 ≤ shortObs q := by
  exact (panelNode_mem (by norm_num : (0:ℝ) ≤ 11/2) (by decide : 0 < 14) q.1.isLt
    (show (if q.2.2 then positivePanelNode q.2.1 else -positivePanelNode q.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

theorem ZeroShortLookup.node_sound {E : ZeroShortLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : ShortTimeNode) (q : ShortObsNode) :
    (E.node p q).Holds (compositeWeight 0 (11/2) 14 q * phi (shortObs q) *
      zeroRiskRatio (Real.exp (-(b*shortTime p*shortObs q))) (zeroK b w (shortTime p))^2) := by
  have hk : 0 ≤ zeroK b w (shortTime p) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hr : Real.exp (-(b*shortTime p*shortObs q)) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hb (shortTime_nonneg p))
      (shortObs_nonneg q)))
  have hX : (E.phase.eval p q).Holds (Real.exp (-(b*shortTime p*shortObs q))) := by
    simpa [shortTime,shortObs,neg_mul] using GridExpLookupSpan.eval_sound (by decide : 0 < 15) (by decide : 0 < 14) hE.1 p q
  exact holds_mul (hE.2.2.2 q) (zeroRatioSqBox_sound hX (hE.2.1 p) hr hk)

def ZeroShortLookup.row (E : ZeroShortLookup) (p : ShortTimeNode) (qs : List ShortObsNode) : DyadicBox :=
  (E.timeWeight p).mul (addBoxes (E.node p) qs)

theorem ZeroShortLookup.row_sound {E : ZeroShortLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : ShortTimeNode) (qs : List ShortObsNode) :
    (E.row p qs).Holds (compositeWeight 0 1 15 p * (qs.map (fun q ↦ compositeWeight 0 (11/2) 14 q *
      realAppendixKernel 0 0 b w (shortTime p) (shortObs q))).sum) := by
  have h := holds_mul (hE.2.2.1 p) (addBoxes_sound qs (fun q _ ↦ E.node_sound hE hb hw p q))
  have hEq : compositeWeight 0 1 15 p * (qs.map (fun q ↦ compositeWeight 0 (11/2) 14 q *
      realAppendixKernel 0 0 b w (shortTime p) (shortObs q))).sum =
      (compositeWeight 0 1 15 p*shortTime p) * (qs.map (fun q ↦
        compositeWeight 0 (11/2) 14 q * phi (shortObs q) *
          zeroRiskRatio (Real.exp (-(b*shortTime p*shortObs q))) (zeroK b w (shortTime p))^2)).sum := by
    rw [mul_assoc (compositeWeight 0 1 15 p) (shortTime p),
      ← List.sum_map_mul_left (r := shortTime p) (l := qs)]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    rw [realAppendixKernel_zero_ratio (b := b) (u := shortTime p) (z := shortObs q) (shortTime_nonneg p) hw]
    unfold zeroK
    ring
  rw [hEq]
  exact h

def ZeroShortLookup.rectangle (E : ZeroShortLookup) : DyadicBox :=
  addBoxes (fun p ↦ E.row p (quadNodes 14)) (quadNodes 15)

theorem ZeroShortLookup.rect_sound {E : ZeroShortLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) : E.rectangle.Holds (zeroRiskShortRule b w) := by
  unfold zeroRiskShortRule
  simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  exact addBoxes_sound _ (fun p _ ↦ E.row_sound hE hb hw p _)

#print axioms ZeroShortLookup.rect_sound
end MathProofs.SequentialRobustLearning
