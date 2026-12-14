import MathProofs.SequentialDyadicZeroRisk

/-! Exact zero-strength rectangle evaluation with independently validated
one-axis constants and a single signed-phase lookup. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

noncomputable def zeroK (b w u : ℝ) : ℝ := (1-w)/w*Real.exp (b^2*u^2/2)

def zeroTimeQ (B W : DyadicBox) (p : TimeNode) : Option DyadicBox :=
  if 0 < W.lo then
    (cachedTimeB B p).map (fun out ↦ ((integer 1).sub W |>.divPos W).mul out)
  else none

def zeroTimeWeight (p : TimeNode) : DyadicBox := (timeWeightBox p).mul (timeBox p)

def zeroObsWeight (q : ObsNode) : Option DyadicBox :=
  (cachedObsZ q).map (fun Z ↦ (obsWeightBox q).mul Z)

theorem zeroTimeQ_sound {B W R : DyadicBox} {b w : ℝ} (hb : B.Holds b) (hw : W.Holds w) (p : TimeNode)
    (he : zeroTimeQ B W p = some R) : R.Holds (zeroK b w (quadTime p)) := by
  unfold zeroTimeQ at he
  split at he
  next hW =>
    cases h : cachedTimeB B p with
    | none => simp [h] at he
    | some D =>
      have hE : ((integer 1).sub W |>.divPos W).mul D = R := by simpa [h] using he
      rw [←hE]
      have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
      exact holds_mul (holds_divPos (holds_sub h₁ hw) hw hW) (cachedTimeB_sound hb p h)
  next => simp at he

theorem zeroTimeWeight_sound (p : TimeNode) :
    (zeroTimeWeight p).Holds (compositeWeight 0 1 112 p*quadTime p) := by
  apply holds_mul
  · simpa [timeWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 112 p)
  · simpa [quadTime,timeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 112 p)

theorem zeroObsWeight_sound (q : ObsNode) {R : DyadicBox} (he : zeroObsWeight q = some R) :
    R.Holds (compositeWeight 0 14 128 q*phi (quadObs q)) := by
  cases h : cachedObsZ q with
  | none => simp [zeroObsWeight,h] at he
  | some Z =>
    have hE : (obsWeightBox q).mul Z = R := by simpa [zeroObsWeight,h] using he
    rw [←hE]
    have hW : (obsWeightBox q).Holds (compositeWeight 0 14 128 q) := by
      simpa [obsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 14 128 q)
    exact holds_mul hW (cachedObsZ_sound q h)

structure ZeroRiskLookup where
  phase : GridExpLookup
  kInput : TimeNode → DyadicBox
  timeWeight : TimeNode → DyadicBox
  obsWeight : ObsNode → DyadicBox

def ZeroRiskLookup.Valid (E : ZeroRiskLookup) (b w : ℝ) : Prop :=
  E.phase.Valid (-b) ∧ (∀ p, (E.kInput p).Holds (zeroK b w (quadTime p))) ∧
    (∀ p, (E.timeWeight p).Holds (compositeWeight 0 1 112 p*quadTime p)) ∧
    (∀ q, (E.obsWeight q).Holds (compositeWeight 0 14 128 q*phi (quadObs q)))

theorem ZeroRiskLookup.valid_of_replay {E : ZeroRiskLookup} {b w : ℝ} {B W : DyadicBox}
    (hb : B.Holds b) (hw : W.Holds w)
    (hp : E.phase.Valid (-b)) (hk : ∀ p, zeroTimeQ B W p = some (E.kInput p))
    (ht : ∀ p, zeroTimeWeight p = E.timeWeight p)
    (hz : ∀ q, zeroObsWeight q = some (E.obsWeight q)) : E.Valid b w := by
  exact ⟨hp,fun p ↦ zeroTimeQ_sound hb hw p (hk p), fun p ↦ ht p ▸ zeroTimeWeight_sound p,
    fun q ↦ zeroObsWeight_sound q (hz q)⟩

def ZeroRiskLookup.node (E : ZeroRiskLookup) (p : TimeNode) (q : ObsNode) : DyadicBox :=
  (E.obsWeight q).mul (zeroRatioSqBox (E.phase.eval p q) (E.kInput p))

theorem zeroObservation_nonnegative (q : ObsNode) : 0 ≤ quadObs q := by
  exact (panelNode_mem (by norm_num : (0:ℝ) ≤ 14) (by decide : 0 < 128) q.1.isLt
    (show (if q.2.2 then positivePanelNode q.2.1 else -positivePanelNode q.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

theorem ZeroRiskLookup.node_sound {E : ZeroRiskLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : TimeNode) (q : ObsNode) :
    (E.node p q).Holds (compositeWeight 0 14 128 q * phi (quadObs q) *
      zeroRiskRatio (Real.exp (-(b*quadTime p*quadObs q))) (zeroK b w (quadTime p))^2) := by
  have hk : 0 ≤ zeroK b w (quadTime p) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hr : Real.exp (-(b*quadTime p*quadObs q)) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hb (timeNode_nonnegative p))
      (zeroObservation_nonnegative q)))
  have hX : (E.phase.eval p q).Holds (Real.exp (-(b*quadTime p*quadObs q))) := by
    simpa [quadTime,quadObs,neg_mul] using GridExpLookup.eval_sound hE.1 p q
  exact holds_mul (hE.2.2.2 q) (zeroRatioSqBox_sound hX (hE.2.1 p) hr hk)

def addBoxes {T : Type} (f : T → DyadicBox) : List T → DyadicBox
  | [] => integer 0
  | x::xs => (f x).add (addBoxes f xs)

theorem addBoxes_sound {T : Type} {f : T → DyadicBox} {g : T → ℝ} (s : List T)
    (h : ∀ t ∈ s, (f t).Holds (g t)) : (addBoxes f s).Holds ((s.map g).sum) := by
  induction s with
  | nil => simpa [addBoxes] using holds_integer 0
  | cons t s ih =>
    exact holds_add (h t (List.mem_cons_self ..)) (ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)))

def ZeroRiskLookup.row (E : ZeroRiskLookup) (p : TimeNode) (qs : List ObsNode) : DyadicBox :=
  (E.timeWeight p).mul (addBoxes (E.node p) qs)

theorem ZeroRiskLookup.row_sound {E : ZeroRiskLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : TimeNode) (qs : List ObsNode) :
    (E.row p qs).Holds (compositeWeight 0 1 112 p * (qs.map (fun q ↦ compositeWeight 0 14 128 q *
      realAppendixKernel 0 0 b w (quadTime p) (quadObs q))).sum) := by
  have h := holds_mul (hE.2.2.1 p) (addBoxes_sound qs (fun q _ ↦ E.node_sound hE hb hw p q))
  have hEq : compositeWeight 0 1 112 p * (qs.map (fun q ↦ compositeWeight 0 14 128 q *
      realAppendixKernel 0 0 b w (quadTime p) (quadObs q))).sum =
      (compositeWeight 0 1 112 p*quadTime p) * (qs.map (fun q ↦
        compositeWeight 0 14 128 q * phi (quadObs q) *
          zeroRiskRatio (Real.exp (-(b*quadTime p*quadObs q))) (zeroK b w (quadTime p))^2)).sum := by
    rw [mul_assoc (compositeWeight 0 1 112 p) (quadTime p),
      ← List.sum_map_mul_left (r := quadTime p) (l := qs)]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    rw [realAppendixKernel_zero_ratio (b := b) (u := quadTime p) (z := quadObs q) (timeNode_nonnegative p) hw]
    unfold zeroK
    ring
  rw [hEq]
  exact h

def ZeroRiskLookup.rectangle (E : ZeroRiskLookup) : DyadicBox :=
  addBoxes (fun p ↦ E.row p (quadNodes 128)) (quadNodes 112)

theorem ZeroRiskLookup.rect_sound {E : ZeroRiskLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) : E.rectangle.Holds (appendixRectRule 0 0 b w) := by
  unfold appendixRectRule
  simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  exact addBoxes_sound _ (fun p _ ↦ E.row_sound hE hb hw p _)

theorem ZeroRiskLookup.full_sound {E : ZeroRiskLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hb' : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    (E.rectangle.add (appendixSlackBox 0)).Holds (J 0 b w) := by
  have h := appendixFullValueHolds_of_rect 0 (by norm_num : |(0:ℝ)| ≤ 11/2) hb' hw (E.rect_sound hE hb hw)
  simpa [appendixFullValue,integratedSaddleJet_zero_eq_J _ _ _ hw] using h

#print axioms ZeroRiskLookup.valid_of_replay
#print axioms ZeroRiskLookup.full_sound
end MathProofs.SequentialRobustLearning
