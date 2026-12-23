import MathProofs.SequentialDyadicBernPhaseW36

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def bernFastJet (i : Fin 3) (eval : DyadicBox → Option DyadicBox)
    (A B W U Z : DyadicBox) : Option DyadicBox := do
  let r ← eval (((A.mul U).mul Z).neg)
  let d ← fastForecast eval B W U Z
  let x := Z.sub (A.mul U)
  let y := Z.add (A.mul U)
  let p ← fastPhi eval x
  let q := r.squareBox
  let t := zeroRatioBox r (integer 0)
  pure (if i = 0 then fastLossAlgebra U p (p.mul q) t d
    else if i = 1 then phaseGasFirstBern U Z x p q t d else phaseGasSecondBern U Z x (A.mul U) p q t d)

theorem bernFastJet_sound (i : Fin 3) {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu0 : 0 ≤ u) (hz0 : 0 ≤ z)
    (he : bernFastJet i eval A B W U Z = some D) :
    D.Holds (realAppendixKernel ⟨i.val,by omega⟩ a b w u z) := by
  let X := Z.sub (A.mul U)
  let Y := Z.add (A.mul U)
  let R := ((A.mul U).mul Z).neg
  change (do
    let r ← eval R
    let d ← fastForecast eval B W U Z
    let p ← fastPhi eval X
    let q := r.squareBox
    let t := zeroRatioBox r (integer 0)
    pure (if i = 0 then fastLossAlgebra U p (p.mul q) t d else
      if i = 1 then phaseGasFirstBern U Z X p q t d else phaseGasSecondBern U Z X (A.mul U) p q t d)) = some D at he
  cases hR : eval R with
  | none => simp [hR] at he
  | some E =>
    cases hd : fastForecast eval B W U Z with
    | none => simp [hR,hd] at he
    | some F =>
      cases hp : fastPhi eval X with
      | none => simp [hR,hd,hp] at he
      | some P =>
        let Q := E.squareBox
        let T := zeroRatioBox E (integer 0)
        have he' : (if i = 0 then fastLossAlgebra U P (P.mul Q) T F
            else if i = 1 then phaseGasFirstBern U Z X P Q T F
              else phaseGasSecondBern U Z X (A.mul U) P Q T F) = D := by
          simpa [hR,hd,hp,Q,T] using he
        have hx := holds_sub hz (holds_mul ha hu)
        have hy := holds_add hz (holds_mul ha hu)
        have hP := fastPhi_sound hExp hx hp
        have hE := hExp (holds_neg (holds_mul (holds_mul ha hu) hz)) hR
        have hQ : (P.mul Q).Holds (phi (z+a*u)) := by
          rw [phi_plus_eq_phi_minus_times_phase_sq]
          exact holds_mul hP (holds_squareBox hE)
        have hd' := fastForecast_sound hExp hb hw hu hz hb0 hw' hu0 hz0 hd
        have hT : T.Holds (Real.tanh (u*z*a)) := by
          rw [show u*z*a=a*u*z by ring,tanh_eq_zeroRiskRatio]
          apply zeroRatioBox_sound hE
          · simpa using holds_integer 0
          · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
              (mul_nonneg (mul_nonneg ha0 hu0) hz0))⟩
          · exact le_rfl
        rw [←he']
        fin_cases i
        · exact fastLossAlgebra_sound hu hP hQ hT hd'
        · exact phaseGasFirstBern_sound hu hz hx hP (holds_squareBox hE) hT hd'
        · exact phaseGasSecondBern_sound hu hz hx (holds_mul ha hu) hP (holds_squareBox hE) hT hd'

#print axioms bernFastJet_sound
end MathProofs.SequentialRobustLearning
