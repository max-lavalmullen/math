import MathProofs.SequentialDyadicGridGeneric
import MathProofs.SequentialDyadicZeroReplay
import MathProofs.SequentialDyadicZeroCoarse

/-! The exact optimized checker specialized to the smaller certified stencil. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev CoarseTimeNode := QNode 36
abbrev CoarseObsNode := QNode 35

noncomputable def coarseTime (p : CoarseTimeNode) := compositeNode 0 1 36 p
noncomputable def coarseObs (q : CoarseObsNode) := compositeNode 0 14 35 q

def coarseTimeBox (p : CoarseTimeNode) : DyadicBox := ratBox (quadNodeQ 0 1 36 p)
def coarseObsBox (p : CoarseObsNode) : DyadicBox := ratBox (quadNodeQ 0 14 35 p)
def coarseTimeWeightBox (p : CoarseTimeNode) : DyadicBox := ratBox (quadWeightQ 0 1 36 p)
def coarseObsWeightBox (p : CoarseObsNode) : DyadicBox := ratBox (quadWeightQ 0 14 35 p)

theorem coarseTime_nonneg (p : CoarseTimeNode) : 0 ≤ coarseTime p := by
  exact (panelNode_mem zero_le_one (by decide : 0 < 36) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

def coarseObsZ (q : CoarseObsNode) : Option DyadicBox :=
  let X := coarseObsBox q
  (expChecked (((X.mul X).neg).divInt 2)).map (fun D ↦ gaussianNormBox.mul D)

def coarseTimeB (B : DyadicBox) (p : CoarseTimeNode) : Option DyadicBox :=
  let X := B.mul (coarseTimeBox p)
  expChecked ((X.mul X).divInt 2)

theorem coarseObsZ_sound (q : CoarseObsNode) {R : DyadicBox}
    (he : coarseObsZ q = some R) : R.Holds (phi (coarseObs q)) := by
  have hZ : (coarseObsBox q).Holds (coarseObs q) := by
    simpa [coarseObs,coarseObsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 14 35 q)
  let T := ((coarseObsBox q).mul (coarseObsBox q)).neg.divInt 2
  cases h : expChecked T with
  | none => have h0 : (expChecked T).map _ = some R := he; simp [h] at h0
  | some Y =>
    have h0 : (expChecked T).map _ = some R := he
    have hR : gaussianNormBox.mul Y = R := Option.some.inj (by simpa [h] using h0)
    rw [←hR]
    have hF := holds_divInt (holds_neg (holds_mul hZ hZ)) (d := 2) (by decide)
    have H := holds_mul holds_gaussianNormBox (holds_expChecked hF h)
    simpa only [Int.cast_ofNat,phi,pow_two,div_eq_mul_inv,mul_comm] using H

theorem coarseTimeB_sound {B R : DyadicBox} {b : ℝ} (hb : B.Holds b) (p : CoarseTimeNode)
    (he : coarseTimeB B p = some R) : R.Holds (Real.exp (b^2*(coarseTime p)^2/2)) := by
  have hT : (coarseTimeBox p).Holds (coarseTime p) := by
    simpa [coarseTime,coarseTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)
  have H := holds_mul hb hT
  have h := holds_divInt (holds_mul H H) (d := 2) (by decide)
  have hR := holds_expChecked h he
  convert hR using 2
  · push_cast
    ring

def coarseTimeQ (B W : DyadicBox) (p : CoarseTimeNode) : Option DyadicBox :=
  if 0 < W.lo then
    (coarseTimeB B p).map (fun out ↦ ((integer 1).sub W |>.divPos W).mul out)
  else none

def coarseTimeWeight (p : CoarseTimeNode) : DyadicBox := (coarseTimeWeightBox p).mul (coarseTimeBox p)

def coarseObsWeight (q : CoarseObsNode) : Option DyadicBox :=
  (coarseObsZ q).map (fun Z ↦ (coarseObsWeightBox q).mul Z)

theorem coarseTimeQ_sound {B W R : DyadicBox} {b w : ℝ} (hb : B.Holds b) (hw : W.Holds w) (p : CoarseTimeNode)
    (he : coarseTimeQ B W p = some R) : R.Holds (zeroK b w (coarseTime p)) := by
  unfold coarseTimeQ at he
  split at he
  next hW =>
    cases h : coarseTimeB B p with
    | none => simp [h] at he
    | some D =>
      have hE : ((integer 1).sub W |>.divPos W).mul D = R := by simpa [h] using he
      rw [←hE]
      have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
      exact holds_mul (holds_divPos (holds_sub h₁ hw) hw hW) (coarseTimeB_sound hb p h)
  next => simp at he

theorem coarseTimeWeight_sound (p : CoarseTimeNode) :
    (coarseTimeWeight p).Holds (compositeWeight 0 1 36 p*coarseTime p) := by
  apply holds_mul
  · simpa [coarseTimeWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 36 p)
  · simpa [coarseTime,coarseTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)

theorem coarseObsWeight_sound (q : CoarseObsNode) {R : DyadicBox} (he : coarseObsWeight q = some R) :
    R.Holds (compositeWeight 0 14 35 q*phi (coarseObs q)) := by
  cases h : coarseObsZ q with
  | none => simp [coarseObsWeight,h] at he
  | some Z =>
    have hE : (coarseObsWeightBox q).mul Z = R := by simpa [coarseObsWeight,h] using he
    rw [←hE]
    have hW : (coarseObsWeightBox q).Holds (compositeWeight 0 14 35 q) := by
      simpa [coarseObsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 14 35 q)
    exact holds_mul hW (coarseObsZ_sound q h)

structure ZeroCoarseLookup where
  phase : GridExpLookupN 36 35
  kInput : CoarseTimeNode → DyadicBox
  timeWeight : CoarseTimeNode → DyadicBox
  obsWeight : CoarseObsNode → DyadicBox

def ZeroCoarseLookup.Valid (E : ZeroCoarseLookup) (b w : ℝ) : Prop :=
  E.phase.Valid (-b) ∧ (∀ p, (E.kInput p).Holds (zeroK b w (coarseTime p))) ∧
    (∀ p, (E.timeWeight p).Holds (compositeWeight 0 1 36 p*coarseTime p)) ∧
    (∀ q, (E.obsWeight q).Holds (compositeWeight 0 14 35 q*phi (coarseObs q)))

theorem ZeroCoarseLookup.valid_of_replay {E : ZeroCoarseLookup} {b w : ℝ} {B W : DyadicBox}
    (hb : B.Holds b) (hw : W.Holds w)
    (hp : E.phase.Valid (-b)) (hk : ∀ p, coarseTimeQ B W p = some (E.kInput p))
    (ht : ∀ p, coarseTimeWeight p = E.timeWeight p)
    (hz : ∀ q, coarseObsWeight q = some (E.obsWeight q)) : E.Valid b w := by
  exact ⟨hp,fun p ↦ coarseTimeQ_sound hb hw p (hk p), fun p ↦ ht p ▸ coarseTimeWeight_sound p,
    fun q ↦ coarseObsWeight_sound q (hz q)⟩

def ZeroCoarseLookup.node (E : ZeroCoarseLookup) (p : CoarseTimeNode) (q : CoarseObsNode) : DyadicBox :=
  (E.obsWeight q).mul (zeroRatioSqBox (E.phase.eval p q) (E.kInput p))

theorem coarseObs_nonneg (q : CoarseObsNode) : 0 ≤ coarseObs q := by
  exact (panelNode_mem (by norm_num : (0:ℝ) ≤ 14) (by decide : 0 < 35) q.1.isLt
    (show (if q.2.2 then positivePanelNode q.2.1 else -positivePanelNode q.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

theorem ZeroCoarseLookup.node_sound {E : ZeroCoarseLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : CoarseTimeNode) (q : CoarseObsNode) :
    (E.node p q).Holds (compositeWeight 0 14 35 q * phi (coarseObs q) *
      zeroRiskRatio (Real.exp (-(b*coarseTime p*coarseObs q))) (zeroK b w (coarseTime p))^2) := by
  have hk : 0 ≤ zeroK b w (coarseTime p) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hr : Real.exp (-(b*coarseTime p*coarseObs q)) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hb (coarseTime_nonneg p))
      (coarseObs_nonneg q)))
  have hX : (E.phase.eval p q).Holds (Real.exp (-(b*coarseTime p*coarseObs q))) := by
    simpa [coarseTime,coarseObs,neg_mul] using GridExpLookupN.eval_sound (by decide : 0 < 36) (by decide : 0 < 35) hE.1 p q
  exact holds_mul (hE.2.2.2 q) (zeroRatioSqBox_sound hX (hE.2.1 p) hr hk)

def ZeroCoarseLookup.row (E : ZeroCoarseLookup) (p : CoarseTimeNode) (qs : List CoarseObsNode) : DyadicBox :=
  (E.timeWeight p).mul (addBoxes (E.node p) qs)

theorem ZeroCoarseLookup.row_sound {E : ZeroCoarseLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : CoarseTimeNode) (qs : List CoarseObsNode) :
    (E.row p qs).Holds (compositeWeight 0 1 36 p * (qs.map (fun q ↦ compositeWeight 0 14 35 q *
      realAppendixKernel 0 0 b w (coarseTime p) (coarseObs q))).sum) := by
  have h := holds_mul (hE.2.2.1 p) (addBoxes_sound qs (fun q _ ↦ E.node_sound hE hb hw p q))
  have hEq : compositeWeight 0 1 36 p * (qs.map (fun q ↦ compositeWeight 0 14 35 q *
      realAppendixKernel 0 0 b w (coarseTime p) (coarseObs q))).sum =
      (compositeWeight 0 1 36 p*coarseTime p) * (qs.map (fun q ↦
        compositeWeight 0 14 35 q * phi (coarseObs q) *
          zeroRiskRatio (Real.exp (-(b*coarseTime p*coarseObs q))) (zeroK b w (coarseTime p))^2)).sum := by
    rw [mul_assoc (compositeWeight 0 1 36 p) (coarseTime p),
      ← List.sum_map_mul_left (r := coarseTime p) (l := qs)]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    rw [realAppendixKernel_zero_ratio (b := b) (u := coarseTime p) (z := coarseObs q) (coarseTime_nonneg p) hw]
    unfold zeroK
    ring
  rw [hEq]
  exact h

def ZeroCoarseLookup.rectangle (E : ZeroCoarseLookup) : DyadicBox :=
  addBoxes (fun p ↦ E.row p (quadNodes 35)) (quadNodes 36)

theorem ZeroCoarseLookup.rect_sound {E : ZeroCoarseLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) : E.rectangle.Holds (zeroRiskCoarseRule b w) := by
  unfold zeroRiskCoarseRule
  simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  exact addBoxes_sound _ (fun p _ ↦ E.row_sound hE hb hw p _)

theorem ZeroCoarseLookup.full_sound {E : ZeroCoarseLookup} {b w : ℝ} (hE : E.Valid b w)
    (hb : 0 ≤ b) (hb' : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1) :
    (E.rectangle.add ((ratio (-986) (10^13)).hull (ratio 986 (10^13)))).Holds (J 0 b w) := by
  have h := E.rect_sound hE hb hw
  have hD := abs_le.mp (zeroRiskCoarseRule_full_error hb' hw)
  have hL := holds_ratio (-986) (10^13) (by norm_num)
  have hU := holds_ratio 986 (10^13) (by norm_num)
  have hl : ((-986:ℤ):ℝ)/((10^13:ℤ):ℝ) ≤ J 0 b w - zeroRiskCoarseRule b w := by
    norm_num at hD ⊢
    exact hD.1
  have hu : J 0 b w - zeroRiskCoarseRule b w ≤ ((986:ℤ):ℝ)/((10^13:ℤ):ℝ) := by
    norm_num at hD ⊢
    exact hD.2
  have hF := holds_add h (holds_hull_between hL hU hl hu)
  rwa [add_sub_cancel] at hF

#print axioms ZeroCoarseLookup.valid_of_replay
#print axioms ZeroCoarseLookup.full_sound
end MathProofs.SequentialRobustLearning
