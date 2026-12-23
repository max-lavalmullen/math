import MathProofs.SequentialGapEntropyFluxW33
import MathProofs.SequentialDyadicNearZero

open Set
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

def logHint (X Y : DyadicBox) : Bool :=
  match expChecked ⟨Y.lo,Y.lo⟩, expChecked ⟨Y.hi,Y.hi⟩ with
  | some L, some H => decide (L.hi ≤ X.lo ∧ X.hi ≤ H.lo)
  | _, _ => false

theorem logHint_sound {X Y : DyadicBox} {x : ℝ} (hx : 0 < x) (hX : X.Holds x)
    (h : logHint X Y = true) : Y.Holds (Real.log x) := by
  unfold logHint at h
  cases hL : expChecked ⟨Y.lo,Y.lo⟩ with
  | none => simp [hL] at h
  | some L =>
    cases hH : expChecked ⟨Y.hi,Y.hi⟩ with
    | none => simp [hL,hH] at h
    | some H =>
      simp only [hL,hH,decide_eq_true_eq] at h
      have hl : (⟨Y.lo,Y.lo⟩ : DyadicBox).Holds Y.lower := ⟨le_rfl,le_rfl⟩
      have hh : (⟨Y.hi,Y.hi⟩ : DyadicBox).Holds Y.upper := ⟨le_rfl,le_rfl⟩
      have ha := holds_expChecked hl hL
      have hb := holds_expChecked hh hH
      have eL : L.upper ≤ X.lower := div_le_div_of_nonneg_right (by exact_mod_cast h.1) scaleR_pos.le
      have eH : X.upper ≤ H.lower := div_le_div_of_nonneg_right (by exact_mod_cast h.2) scaleR_pos.le
      exact ⟨(Real.le_log_iff_exp_le hx).mpr (ha.2.trans (eL.trans hX.1)),
        (Real.log_le_iff_le_exp hx).mpr (hX.2.trans (eH.trans hb.1))⟩

def entropyLikeTerminal (B Z : DyadicBox) : Option DyadicBox := do
  let C := (B.squareBox.divInt 2).neg
  let R := B.mul Z
  let E ← expChecked (C.add R)
  let F ← expChecked (C.sub R)
  pure ((E.add F).divInt 2)

theorem entropyLikeTerminal_sound {B Z X : DyadicBox} {b z : ℝ}
    (hB : B.Holds b) (hZ : Z.Holds z) (h : entropyLikeTerminal B Z = some X) :
    X.Holds (gapLikelihood b 1 z) := by
  let C := (B.squareBox.divInt 2).neg
  let R := B.mul Z
  have hc := holds_neg (holds_divInt (holds_squareBox hB) (d := 2) (by decide))
  have hr := holds_mul hB hZ
  change (do
    let E ← expChecked (C.add R)
    let F ← expChecked (C.sub R)
    pure ((E.add F).divInt 2)) = some X at h
  cases hE : expChecked (C.add R) with
  | none => simp [hE] at h
  | some E =>
    cases hF : expChecked (C.sub R) with
    | none => simp [hE,hF] at h
    | some F =>
      rw [hE,hF] at h
      change some ((E.add F).divInt 2) = some X at h
      rw [← Option.some.inj h]
      have he := holds_expChecked (holds_add hc hr) hE
      have hf := holds_expChecked (holds_sub hc hr) hF
      have H := holds_divInt (holds_add he hf) (d := 2) (by decide)
      convert H using 1
      simp only [gapLikelihood,mul_one,one_pow,Real.cosh_eq,Int.cast_ofNat]
      rw [Real.exp_add,sub_eq_add_neg,Real.exp_add]
      ring

def entropyMixBox (W X : DyadicBox) : DyadicBox :=
  ((integer 1).sub W).add (W.mul X)

def entropyTerminalNode (B W Z hintL hintM : DyadicBox) : Option DyadicBox := do
  let X ← entropyLikeTerminal B Z
  let P ← stablePhi Z
  let M := entropyMixBox W X
  if logHint X hintL && logHint M hintM then
    pure (P.mul ((X.mul hintL).add (((integer 1).sub X).mul hintM)))
  else none

theorem entropyTerminalNode_sound {B W Z hiL hiM Y : DyadicBox} {b w z : ℝ}
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1) (hZ : Z.Holds z)
    (h : entropyTerminalNode B W Z hiL hiM = some Y) :
    Y.Holds (gapEntropyDensity b w 1 z) := by
  unfold entropyTerminalNode at h
  cases hX : entropyLikeTerminal B Z with
  | none => simp [hX] at h
  | some X =>
    cases hP : stablePhi Z with
    | none => simp [hX,hP] at h
    | some P =>
      rw [hX,hP] at h
      change (if logHint X hiL && logHint (entropyMixBox W X) hiM then
        some (P.mul ((X.mul hiL).add (((integer 1).sub X).mul hiM))) else none) = some Y at h
      split at h
      rename_i hc
      · have hc' := Bool.and_eq_true_iff.mp hc
        rw [←Option.some.inj h]
        have hx := entropyLikeTerminal_sound hB hZ hX
        have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
        have hm : (entropyMixBox W X).Holds (gapMix w (gapLikelihood b 1 z)) :=
          holds_add (holds_sub h1 hW) (holds_mul hW hx)
        have hlogL := logHint_sound (gapLikelihood_pos b 1 z) hx hc'.1
        have hlogM := logHint_sound (gapMix_pos hw (gapLikelihood_pos b 1 z)) hm hc'.2
        exact holds_mul (stablePhi_sound hZ hP)
          (holds_add (holds_mul hx hlogL) (holds_mul (holds_sub h1 hx) hlogM))
      · cases h

#print axioms entropyTerminalNode_sound
end MathProofs.SequentialRobustLearning.DyadicBox
