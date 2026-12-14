import MathProofs.SequentialDyadicFixedStateMonotoneW40

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1500000

def dyadicNormK_w40 (eval : DyadicBox → Option DyadicBox) (B W U : DyadicBox) :
    Option DyadicBox := do
  if W.lo ≤ 0 then none else
    let E ← eval ((B.mul U).squareBox.divInt 2)
    some ((((integer 2).mul ((integer 1).sub W)).divPos W).mul E)

theorem dyadicNormK_sound_w40 {eval : DyadicBox → Option DyadicBox}
    (he : ExpSound eval) {B W U K : DyadicBox} {b w u : ℝ}
    (hB : B.Holds b) (hW : W.Holds w) (hU : U.Holds u)
    (h : dyadicNormK_w40 eval B W U = some K) :
    K.Holds (2*((1-w)/w)*Real.exp (b^2*u^2/2)) := by
  unfold dyadicNormK_w40 at h
  split at h
  · contradiction
  rename_i hWL
  cases hE : eval ((B.mul U).squareBox.divInt 2) with
  | none => simp [hE] at h
  | some E =>
    simp only [hE,Option.bind_some] at h
    rw [←Option.some.inj h]
    have hT := holds_divInt (holds_squareBox (holds_mul hB hU)) (show (0:ℤ) < 2 by decide)
    have H := holds_mul (holds_divPos (holds_mul (holds_integer 2)
      (holds_sub (holds_integer 1) hW)) hW (lt_of_not_ge hWL)) (he hT hE)
    convert H using 1 <;> push_cast <;> ring

def dyadicNormBranchW40 (eval : DyadicBox → Option DyadicBox) (K BU Y : DyadicBox) :
    Option DyadicBox := do
  let V ← eval (BU.mul Y)
  dyadicTightNormW40 K V

theorem dyadicNormBranch_sound_w40 {eval : DyadicBox → Option DyadicBox} (he : ExpSound eval)
    {K BU Y F : DyadicBox} {k bu y : ℝ} (hk : K.Holds k) (hk0 : 0 ≤ k)
    (hBU : BU.Holds bu) (hY : Y.Holds y)
    (h : dyadicNormBranchW40 eval K BU Y = some F) :
    F.Holds (fixedNormWeightW40 k (Real.exp (bu*y))) := by
  unfold dyadicNormBranchW40 at h
  cases he' : eval (BU.mul Y) with
  | none => simp [he'] at h
  | some V =>
    simp only [he',Option.bind_some] at h
    exact dyadicTightNorm_sound_w40 hk (he (holds_mul hBU hY) he') hk0 h

def dyadicShiftFixedWithK_w40 (eval : DyadicBox → Option DyadicBox) (A B K U Z : DyadicBox) :
    Option DyadicBox := do
  let T := A.mul U
  let BU := B.mul U
  let P ← dyadicNormBranchW40 eval K BU (Z.add T)
  let N ← dyadicNormBranchW40 eval K BU (Z.neg.add T)
  let G ← fastPhi eval Z
  let coeff := ((U.mul Z).mul G).mul (B.mul (U.squareBox.mul U))
  some (coeff.mul (P.sub N))

theorem dyadicShiftFixedWithK_sound_w40 {eval : DyadicBox → Option DyadicBox} (he : ExpSound eval)
    {A B K U Z F : DyadicBox} {a b w u z : ℝ}
    (hA : A.Holds a) (hB : B.Holds b)
    (hK : K.Holds (2*((1-w)/w)*Real.exp (b^2*u^2/2)))
    (hU : U.Holds u) (hZ : Z.Holds z) (hw : w ∈ Ioo 0 1)
    (h : dyadicShiftFixedWithK_w40 eval A B K U Z = some F) :
    F.Holds (shiftedFixedStateFirstW39 a b w u z) := by
  unfold dyadicShiftFixedWithK_w40 at h
  dsimp only at h
  cases hp : dyadicNormBranchW40 eval K (B.mul U) (Z.add (A.mul U)) with
  | none => simp [hp] at h
  | some P =>
    cases hn : dyadicNormBranchW40 eval K (B.mul U) (Z.neg.add (A.mul U)) with
    | none => simp [hp,hn] at h
    | some N =>
      cases hg : fastPhi eval Z with
      | none => simp [hp,hn,hg] at h
      | some G =>
        simp only [hp,hn,hg] at h
        rw [←Option.some.inj h]
        have hK0 : 0 ≤ 2*((1-w)/w)*Real.exp (b^2*u^2/2) :=
          mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le))
            (Real.exp_nonneg _)
        have hP := dyadicNormBranch_sound_w40 he hK hK0 (holds_mul hB hU)
          (holds_add hZ (holds_mul hA hU)) hp
        have hN := dyadicNormBranch_sound_w40 he hK hK0 (holds_mul hB hU)
          (holds_add (holds_neg hZ) (holds_mul hA hU)) hn
        have hC := holds_mul (holds_mul (holds_mul hU hZ) (fastPhi_sound he hZ hg))
          (holds_mul hB (holds_mul (holds_squareBox hU) hU))
        unfold shiftedFixedStateFirstW39
        rw [fixedNorm_weight_eq_w40 b w u _ hw, fixedNorm_weight_eq_w40 b w u _ hw]
        convert holds_mul hC (holds_sub hP hN) using 1 <;> ring

def dyadicShiftFixedFastW40 (eval : DyadicBox → Option DyadicBox) (A B W U Z : DyadicBox) :
    Option DyadicBox := do
  let K ← dyadicNormK_w40 eval B W U
  dyadicShiftFixedWithK_w40 eval A B K U Z

theorem dyadicShiftFixedFast_sound_w40 {eval : DyadicBox → Option DyadicBox} (he : ExpSound eval)
    {A B W U Z F : DyadicBox} {a b w u z : ℝ}
    (hA : A.Holds a) (hB : B.Holds b) (hW : W.Holds w)
    (hU : U.Holds u) (hZ : Z.Holds z) (hw : w ∈ Ioo 0 1)
    (h : dyadicShiftFixedFastW40 eval A B W U Z = some F) :
    F.Holds (shiftedFixedStateFirstW39 a b w u z) := by
  unfold dyadicShiftFixedFastW40 at h
  cases hK : dyadicNormK_w40 eval B W U with
  | none => simp [hK] at h
  | some K =>
    simp only [hK,Option.bind_some] at h
    exact dyadicShiftFixedWithK_sound_w40 he hA hB
      (dyadicNormK_sound_w40 he hB hW hU hK) hU hZ hw h

#print axioms dyadicShiftFixedWithK_sound_w40
#print axioms dyadicShiftFixedFast_sound_w40
end MathProofs.SequentialRobustLearning
