import MathProofs.SequentialGaussianGapWeightDerivative
import MathProofs.SequentialDyadicNearZero

open Set
namespace MathProofs.SequentialRobustLearning
namespace DyadicBox
set_option maxHeartbeats 1000000

def gapWeightDenBox (W R E : DyadicBox) : DyadicBox :=
  (W.mul ((integer 1).add R.squareBox)).add (((integer 1).sub W).mul E)

def gapWeightMagBox (U W R E P : DyadicBox) : Option DyadicBox := do
  let d := gapWeightDenBox W R E
  let d3 := d.squareBox.mul d
  if 0 < d3.lo then
    let n := ((U.mul P).mul (((integer 1).sub R.squareBox).squareBox)).mul ((integer 2).mul E)
    pure (n.divPos d3).clampNonneg
  else none

theorem gapWeightMagBox_sound {U W R E P A : DyadicBox} {b w u z : ℝ}
    (hu : U.Holds u) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1) (hu₀ : 0 ≤ u)
    (hR : R.Holds (Real.exp (-(b*u*z))))
    (hE : E.Holds (2*Real.exp (-(b*u*z))*Real.exp (b^2*u^2/2)))
    (hP : P.Holds (phi z)) (ha : gapWeightMagBox U W R E P = some A) :
    A.Holds (-gapWeightJet b w u z) := by
  let r := Real.exp (-(b*u*z))
  let e := 2*r*Real.exp (b^2*u^2/2)
  let d := w*(1+r^2)+(1-w)*e
  let D := gapWeightDenBox W R E
  let N := ((U.mul P).mul (((integer 1).sub R.squareBox).squareBox)).mul ((integer 2).mul E)
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hD : D.Holds d := holds_add (holds_mul hw (holds_add h1 (holds_squareBox hR)))
    (holds_mul (holds_sub h1 hw) hE)
  have h3 : (D.squareBox.mul D).Holds (d^2*d) := holds_mul (holds_squareBox hD) hD
  have hN : N.Holds ((u*phi z*(1-r^2)^2)*(2*e)) :=
    holds_mul (holds_mul (holds_mul hu hP) (holds_squareBox (holds_sub h1 (holds_squareBox hR))))
      (holds_mul h2 hE)
  change (if 0 < (D.squareBox.mul D).lo then some (N.divPos (D.squareBox.mul D)).clampNonneg else none)
    = some A at ha
  split at ha
  next hp =>
    rw [←Option.some.inj ha]
    apply holds_clampNonneg _ (neg_nonneg.mpr (gapWeightJet_nonpos hu₀ hw₀))
    have h := holds_divPos hN h3 hp
    change ((N.divPos (D.squareBox.mul D))).Holds
      (-((-(u*phi z*(1-r^2)^2))*(2*e)/d^3))
    have hh : -((-(u*phi z*(1-r^2)^2))*(2*e)/d^3) =
        (u*phi z*(1-r^2)^2)*(2*e)/(d^2*d) := by
      rw [show d^3 = d^2*d by ring, ← neg_div, ← neg_mul,neg_neg]
    rwa [hh]
  next => cases ha

def gapWeightCell (B W U Z : DyadicBox) : Option DyadicBox := do
  let X := B.mul U
  let R ← expChecked ((X.mul Z).neg)
  let T ← expChecked (X.squareBox.divInt 2)
  let P ← stablePhi Z
  gapWeightMagBox U W R (((integer 2).mul R).mul T) P

theorem gapWeightCell_sound {B W U Z A : DyadicBox} {b w u z : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1) (hu : U.Holds u)
    (hu₀ : 0 ≤ u) (hz : Z.Holds z) (ha : gapWeightCell B W U Z = some A) :
    A.Holds (-gapWeightJet b w u z) := by
  let X := B.mul U
  change (do
    let R ← expChecked ((X.mul Z).neg)
    let T ← expChecked (X.squareBox.divInt 2)
    let P ← stablePhi Z
    gapWeightMagBox U W R (((integer 2).mul R).mul T) P) = some A at ha
  cases hR : expChecked ((X.mul Z).neg) with
  | none => simp [hR] at ha
  | some R =>
    cases hT : expChecked (X.squareBox.divInt 2) with
    | none => simp [hR,hT] at ha
    | some T =>
      cases hP : stablePhi Z with
      | none => simp [hR,hT,hP] at ha
      | some P =>
        simp only [hR,hT,hP] at ha
        have hR' := holds_expChecked (holds_neg (holds_mul (holds_mul hb hu) hz)) hR
        have hT' := holds_expChecked (holds_divInt (holds_squareBox (holds_mul hb hu)) (d := 2) (by decide)) hT
        have hT'' : T.Holds (Real.exp (b^2*u^2/2)) := by
          convert hT' using 2
          push_cast
          ring
        have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
        exact gapWeightMagBox_sound hu hw hw₀ hu₀ hR' (holds_mul (holds_mul h2 hR') hT'')
          (stablePhi_sound hz hP) ha

#print axioms gapWeightMagBox_sound
#print axioms gapWeightCell_sound

end DyadicBox
end MathProofs.SequentialRobustLearning
