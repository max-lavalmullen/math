import MathProofs.SequentialDyadicGridSpan
import MathProofs.SequentialDyadicZeroReplay
import MathProofs.SequentialGaussianGapShortRect

/-! The exact optimized checker specialized to the smaller certified stencil. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev GapShortTimeNode := QNode 16
abbrev GapShortObsNode := QNode 16

noncomputable def gapShortTime (p : GapShortTimeNode) := compositeNode 0 1 16 p
noncomputable def gapShortObs (q : GapShortObsNode) := compositeNode 0 (6) 16 q

def gapShortTimeBox (p : GapShortTimeNode) : DyadicBox := ratBox (quadNodeQ 0 1 16 p)
def gapShortObsBox (p : GapShortObsNode) : DyadicBox := ratBox (quadNodeQ 0 (6) 16 p)
def gapShortTimeWeightBox (p : GapShortTimeNode) : DyadicBox := ratBox (quadWeightQ 0 1 16 p)
def gapShortObsWeightBox (p : GapShortObsNode) : DyadicBox := ratBox (quadWeightQ 0 (6) 16 p)

theorem gapShortTime_nonneg (p : GapShortTimeNode) : 0 ≤ gapShortTime p := by
  exact (panelNode_mem zero_le_one (by decide : 0 < 16) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

def gapShortObsZ (q : GapShortObsNode) : Option DyadicBox :=
  let X := gapShortObsBox q
  (expChecked (((X.mul X).neg).divInt 2)).map (fun D ↦ gaussianNormBox.mul D)

def gapShortTimeB (B : DyadicBox) (p : GapShortTimeNode) : Option DyadicBox :=
  let X := B.mul (gapShortTimeBox p)
  expChecked ((X.mul X).divInt 2)

theorem gapShortObsZ_sound (q : GapShortObsNode) {R : DyadicBox}
    (he : gapShortObsZ q = some R) : R.Holds (phi (gapShortObs q)) := by
  have hZ : (gapShortObsBox q).Holds (gapShortObs q) := by
    simpa [gapShortObs,gapShortObsBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 (6) 16 q)
  let T := ((gapShortObsBox q).mul (gapShortObsBox q)).neg.divInt 2
  cases h : expChecked T with
  | none => have h0 : (expChecked T).map _ = some R := he; simp [h] at h0
  | some Y =>
    have h0 : (expChecked T).map _ = some R := he
    have hR : gaussianNormBox.mul Y = R := Option.some.inj (by simpa [h] using h0)
    rw [←hR]
    have hF := holds_divInt (holds_neg (holds_mul hZ hZ)) (d := 2) (by decide)
    have H := holds_mul holds_gaussianNormBox (holds_expChecked hF h)
    simpa only [Int.cast_ofNat,phi,pow_two,div_eq_mul_inv,mul_comm] using H

theorem gapShortTimeB_sound {B R : DyadicBox} {b : ℝ} (hb : B.Holds b) (p : GapShortTimeNode)
    (he : gapShortTimeB B p = some R) : R.Holds (Real.exp (b^2*(gapShortTime p)^2/2)) := by
  have hT : (gapShortTimeBox p).Holds (gapShortTime p) := by
    simpa [gapShortTime,gapShortTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 16 p)
  have H := holds_mul hb hT
  have h := holds_divInt (holds_mul H H) (d := 2) (by decide)
  have hR := holds_expChecked h he
  convert hR using 2
  · push_cast
    ring

def gapShortTimeQ (B W : DyadicBox) (p : GapShortTimeNode) : Option DyadicBox :=
  if 0 < W.lo then
    (gapShortTimeB B p).map (fun out ↦ ((integer 1).sub W |>.divPos W).mul out)
  else none

def gapShortTimeWeight (p : GapShortTimeNode) : DyadicBox := (gapShortTimeWeightBox p).mul (gapShortTimeBox p)

def gapShortObsWeight (q : GapShortObsNode) : Option DyadicBox :=
  (gapShortObsZ q).map (fun Z ↦ (gapShortObsWeightBox q).mul Z)

theorem gapShortTimeQ_sound {B W R : DyadicBox} {b w : ℝ} (hb : B.Holds b) (hw : W.Holds w) (p : GapShortTimeNode)
    (he : gapShortTimeQ B W p = some R) : R.Holds (zeroK b w (gapShortTime p)) := by
  unfold gapShortTimeQ at he
  split at he
  next hW =>
    cases h : gapShortTimeB B p with
    | none => simp [h] at he
    | some D =>
      have hE : ((integer 1).sub W |>.divPos W).mul D = R := by simpa [h] using he
      rw [←hE]
      have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
      exact holds_mul (holds_divPos (holds_sub h₁ hw) hw hW) (gapShortTimeB_sound hb p h)
  next => simp at he

theorem gapShortTimeWeight_sound (p : GapShortTimeNode) :
    (gapShortTimeWeight p).Holds (compositeWeight 0 1 16 p*gapShortTime p) := by
  apply holds_mul
  · simpa [gapShortTimeWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 16 p)
  · simpa [gapShortTime,gapShortTimeBox,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 16 p)

theorem gapShortObsWeight_sound (q : GapShortObsNode) {R : DyadicBox} (he : gapShortObsWeight q = some R) :
    R.Holds (compositeWeight 0 (6) 16 q*phi (gapShortObs q)) := by
  cases h : gapShortObsZ q with
  | none => simp [gapShortObsWeight,h] at he
  | some Z =>
    have hE : (gapShortObsWeightBox q).mul Z = R := by simpa [gapShortObsWeight,h] using he
    rw [←hE]
    have hW : (gapShortObsWeightBox q).Holds (compositeWeight 0 (6) 16 q) := by
      simpa [gapShortObsWeightBox,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 (6) 16 q)
    exact holds_mul hW (gapShortObsZ_sound q h)

structure ZeroGapShortLookup where
  phase : GridExpLookupSpan 16 16
  kInput : GapShortTimeNode → DyadicBox
  timeWeight : GapShortTimeNode → DyadicBox
  obsWeight : GapShortObsNode → DyadicBox

def ZeroGapShortLookup.Valid (E : ZeroGapShortLookup) (b w : ℝ) : Prop :=
  E.phase.Valid (6) (-b) ∧ (∀ p, (E.kInput p).Holds (zeroK b w (gapShortTime p))) ∧
    (∀ p, (E.timeWeight p).Holds (compositeWeight 0 1 16 p*gapShortTime p)) ∧
    (∀ q, (E.obsWeight q).Holds (compositeWeight 0 (6) 16 q*phi (gapShortObs q)))

theorem ZeroGapShortLookup.valid_of_replay {E : ZeroGapShortLookup} {b w : ℝ} {B W : DyadicBox}
    (hb : B.Holds b) (hw : W.Holds w)
    (hp : E.phase.Valid (6) (-b)) (hk : ∀ p, gapShortTimeQ B W p = some (E.kInput p))
    (ht : ∀ p, gapShortTimeWeight p = E.timeWeight p)
    (hz : ∀ q, gapShortObsWeight q = some (E.obsWeight q)) : E.Valid b w := by
  exact ⟨hp,fun p ↦ gapShortTimeQ_sound hb hw p (hk p), fun p ↦ ht p ▸ gapShortTimeWeight_sound p,
    fun q ↦ gapShortObsWeight_sound q (hz q)⟩

def gapRho (W : DyadicBox) : DyadicBox := ((integer 1).sub W).divPos W

theorem gapRho_sound {W : DyadicBox} {w : ℝ} (hw : W.Holds w) (hW : 0 < W.lo) :
    (gapRho W).Holds ((1-w)/w) := by
  have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  exact holds_divPos (holds_sub h₁ hw) hw hW

def gapDenom (R : DyadicBox) :=
  (integer 1).add ((R.mul R).clampNonneg)

theorem gapDenom_pos (R : DyadicBox) : 0 < (gapDenom R).lo := by
  unfold gapDenom add integer point clampNonneg
  have h := le_max_left 0 (R.mul R).lo
  norm_num [scale] at *
  omega

theorem gapDenom_sound {R : DyadicBox} {r : ℝ} (hr : R.Holds r) :
    (gapDenom R).Holds (1+r^2) := by
  unfold gapDenom
  have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  exact holds_add h₁ (holds_clampNonneg (by simpa only [pow_two] using holds_mul hr hr) (sq_nonneg r))

def gapFactor (C K R : DyadicBox) : DyadicBox :=
  ((((integer 2).mul C).mul K |>.mul R).divPos (gapDenom R)).sub (integer 1)

theorem gapFactor_sound {C K R : DyadicBox} {c k r : ℝ} (hc : C.Holds c)
    (hk : K.Holds k) (hr : R.Holds r) :
    (gapFactor C K R).Holds (2*c*k*r/(1+r^2)-1) := by
  have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h₂ : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  exact holds_sub (holds_divPos (holds_mul (holds_mul (holds_mul h₂ hc) hk) hr)
    (gapDenom_sound hr) (gapDenom_pos R)) h₁

def ZeroGapShortLookup.node (E : ZeroGapShortLookup) (C : DyadicBox)
    (p : GapShortTimeNode) (q : GapShortObsNode) : DyadicBox :=
  let R := E.phase.eval p q
  let K := E.kInput p
  ((E.obsWeight q).mul (zeroRatioSqBox R K)).mul (gapFactor C K R)

theorem gapShortObs_nonneg (q : GapShortObsNode) : 0 ≤ gapShortObs q := by
  exact (panelNode_mem (by norm_num : (0:ℝ) ≤ 6) (by decide : 0 < 16) q.1.isLt
    (show (if q.2.2 then positivePanelNode q.2.1 else -positivePanelNode q.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1

theorem ZeroGapShortLookup.node_sound {E : ZeroGapShortLookup} {C : DyadicBox} {b w : ℝ} (hE : E.Valid b w) (hC : C.Holds ((1-w)/w))
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : GapShortTimeNode) (q : GapShortObsNode) :
    (E.node C p q).Holds (compositeWeight 0 (6) 16 q * phi (gapShortObs q) *
      zeroRiskRatio (Real.exp (-(b*gapShortTime p*gapShortObs q))) (zeroK b w (gapShortTime p))^2 *
        (2*((1-w)/w)*zeroK b w (gapShortTime p)*Real.exp (-(b*gapShortTime p*gapShortObs q))/
          (1+Real.exp (-(b*gapShortTime p*gapShortObs q))^2)-1)) := by
  have hk : 0 ≤ zeroK b w (gapShortTime p) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hr : Real.exp (-(b*gapShortTime p*gapShortObs q)) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hb (gapShortTime_nonneg p))
      (gapShortObs_nonneg q)))
  have hX : (E.phase.eval p q).Holds (Real.exp (-(b*gapShortTime p*gapShortObs q))) := by
    simpa [gapShortTime,gapShortObs,neg_mul] using GridExpLookupSpan.eval_sound (by decide : 0 < 16) (by decide : 0 < 16) hE.1 p q
  exact holds_mul (holds_mul (hE.2.2.2 q) (zeroRatioSqBox_sound hX (hE.2.1 p) hr hk))
    (gapFactor_sound hC (hE.2.1 p) hX)

def ZeroGapShortLookup.row (E : ZeroGapShortLookup) (C : DyadicBox) (p : GapShortTimeNode) (qs : List GapShortObsNode) : DyadicBox :=
  (E.timeWeight p).mul (addBoxes (E.node C p) qs)

theorem ZeroGapShortLookup.row_sound {E : ZeroGapShortLookup} {C : DyadicBox} {b w : ℝ} (hE : E.Valid b w) (hC : C.Holds ((1-w)/w))
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) (p : GapShortTimeNode) (qs : List GapShortObsNode) :
    (E.row C p qs).Holds (compositeWeight 0 1 16 p * (qs.map (fun q ↦ compositeWeight 0 (6) 16 q *
      shortGapKernel b w (gapShortTime p) (gapShortObs q))).sum) := by
  have h := holds_mul (hE.2.2.1 p) (addBoxes_sound qs (fun q _ ↦ E.node_sound hE hC hb hw p q))
  have hEq : compositeWeight 0 1 16 p * (qs.map (fun q ↦ compositeWeight 0 (6) 16 q *
      shortGapKernel b w (gapShortTime p) (gapShortObs q))).sum =
      (compositeWeight 0 1 16 p*gapShortTime p) * (qs.map (fun q ↦
        compositeWeight 0 (6) 16 q * phi (gapShortObs q) *
          zeroRiskRatio (Real.exp (-(b*gapShortTime p*gapShortObs q))) (zeroK b w (gapShortTime p))^2 *
          (2*((1-w)/w)*zeroK b w (gapShortTime p)*Real.exp (-(b*gapShortTime p*gapShortObs q))/
            (1+Real.exp (-(b*gapShortTime p*gapShortObs q))^2)-1))).sum := by
    rw [mul_assoc (compositeWeight 0 1 16 p) (gapShortTime p),
      ← List.sum_map_mul_left (r := gapShortTime p) (l := qs)]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    rw [shortGapKernel,gaussian_contactGap_kernel_factored (b := b) (u := gapShortTime p) (z := gapShortObs q) (gapShortTime_nonneg p) hw]
    unfold zeroK
    ring
  rw [hEq]
  exact h

def ZeroGapShortLookup.rectangle (E : ZeroGapShortLookup) (C : DyadicBox) : DyadicBox :=
  addBoxes (fun p ↦ E.row C p (quadNodes 16)) (quadNodes 16)

theorem ZeroGapShortLookup.rect_sound {E : ZeroGapShortLookup} {C : DyadicBox} {b w : ℝ} (hE : E.Valid b w) (hC : C.Holds ((1-w)/w))
    (hb : 0 ≤ b) (hw : w ∈ Ioo 0 1) : (E.rectangle C).Holds (shortGapRule b w) := by
  unfold shortGapRule
  simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  exact addBoxes_sound _ (fun p _ ↦ E.row_sound hE hC hb hw p _)

#print axioms ZeroGapShortLookup.rect_sound
end MathProofs.SequentialRobustLearning
