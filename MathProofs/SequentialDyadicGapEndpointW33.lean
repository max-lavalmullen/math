import MathProofs.SequentialDyadicGapWeightGrid

open Set
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def gapEndpointBox (W R E P : DyadicBox) : Option DyadicBox :=
  let c := (integer 1).add R.squareBox
  let d := (gapWeightDenBox W R E).squareBox
  if 0 < c.lo ∧ 0 < d.lo then
    let h := ((integer 1).sub R.squareBox).squareBox
    let q := ((E.divPos c).mul (((integer 1).sub W).squareBox)).sub W.squareBox
    some ((P.mul h).mul (q.divPos d))
  else none

theorem gapEndpointBox_sound {W R E P A : DyadicBox} {b w z : ℝ}
    (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1)
    (hr : R.Holds (Real.exp (-(b*z))))
    (he : E.Holds (2*Real.exp (-(b*z))*Real.exp (b^2/2)))
    (hp : P.Holds (phi z)) (hA : gapEndpointBox W R E P = some A) :
    A.Holds (gapWeightKernel b w 1 z) := by
  let c := (integer 1).add R.squareBox
  let d := (gapWeightDenBox W R E).squareBox
  let r := Real.exp (-(b*z))
  let e := 2*r*Real.exp (b^2/2)
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have hc : c.Holds (1+r^2) := holds_add h1 (holds_squareBox hr)
  have hd : d.Holds ((w*(1+r^2)+(1-w)*e)^2) := holds_squareBox
    (holds_add (holds_mul hw hc) (holds_mul (holds_sub h1 hw) he))
  unfold gapEndpointBox at hA
  dsimp only at hA
  split at hA
  rename_i hh
  · rw [←Option.some.inj hA]
    have hq := holds_sub
      (holds_mul (holds_divPos he hc hh.1) (holds_squareBox (holds_sub h1 hw)))
      (holds_squareBox hw)
    have h := holds_mul (holds_mul hp (holds_squareBox (holds_sub h1 (holds_squareBox hr))))
      (holds_divPos hq hd hh.2)
    rw [gapWeightKernel_eq_quotient zero_le_one hw₀]
    simpa [r,e,gapWeightQuotient] using h
  · cases hA

def gapEndpointCell (B W Z : DyadicBox) : Option DyadicBox := do
  let R ← expChecked ((B.mul Z).neg)
  let T ← expChecked (B.squareBox.divInt 2)
  let P ← stablePhi Z
  gapEndpointBox W R (((integer 2).mul R).mul T) P

theorem gapEndpointCell_sound {B W Z A : DyadicBox} {b w z : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1) (hz : Z.Holds z)
    (hA : gapEndpointCell B W Z = some A) :
    A.Holds (gapWeightKernel b w 1 z) := by
  unfold gapEndpointCell at hA
  cases hR : expChecked ((B.mul Z).neg) with
  | none => simp [hR] at hA
  | some R =>
    cases hT : expChecked (B.squareBox.divInt 2) with
    | none => simp [hR,hT] at hA
    | some T =>
      cases hP : stablePhi Z with
      | none => simp [hR,hT,hP] at hA
      | some P =>
        simp only [hR,hT,hP] at hA
        have hr := holds_expChecked (holds_neg (holds_mul hb hz)) hR
        have ht := holds_expChecked (holds_divInt (holds_squareBox hb) (d := 2) (by decide)) hT
        have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
        exact gapEndpointBox_sound hw hw₀ hr (holds_mul (holds_mul h2 hr) ht)
          (stablePhi_sound hz hP) hA

#print axioms gapEndpointCell_sound
end MathProofs.SequentialRobustLearning.DyadicBox
