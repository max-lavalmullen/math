import MathProofs.SequentialDyadicFastAdditionalJets

/-! Both translated densities use one evaluated Gaussian and the same
nonpositive exponential as the oracle tanh. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1300000

theorem phi_plus_eq_phi_minus_times_phase_sq (a u z : ℝ) :
    phi (z+a*u) = phi (z-a*u) * Real.exp (-(a*u*z))^2 := by
  unfold phi
  rw [show -(z+a*u)^2/2 = -(z-a*u)^2/2 + (-(a*u*z) + -(a*u*z)) by ring,
    Real.exp_add, Real.exp_add, div_mul_eq_mul_div]
  simp only [pow_two]

def factoredFastJet (i : Fin 3) (eval : DyadicBox → Option DyadicBox)
    (A B W U Z : DyadicBox) : Option DyadicBox := do
  let r ← eval (((A.mul U).mul Z).neg)
  let d ← fastForecast eval B W U Z
  let x := Z.sub (A.mul U)
  let y := Z.add (A.mul U)
  let p ← fastPhi eval x
  let q := p.mul r.squareBox
  let t := zeroRatioBox r (integer 0)
  pure (if i = 0 then fastLossAlgebra U p q t d
    else if i = 1 then firstJetAlgebra U Z x y p q t d else fastSecondAlgebra U Z x y p q t d)

theorem factoredFastJet_sound (i : Fin 3) {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu0 : 0 ≤ u) (hz0 : 0 ≤ z)
    (he : factoredFastJet i eval A B W U Z = some D) :
    D.Holds (realAppendixKernel ⟨i.val,by omega⟩ a b w u z) := by
  let X := Z.sub (A.mul U)
  let Y := Z.add (A.mul U)
  let R := ((A.mul U).mul Z).neg
  change (do
    let r ← eval R
    let d ← fastForecast eval B W U Z
    let p ← fastPhi eval X
    let q := p.mul r.squareBox
    let t := zeroRatioBox r (integer 0)
    pure (if i = 0 then fastLossAlgebra U p q t d else
      if i = 1 then firstJetAlgebra U Z X Y p q t d else fastSecondAlgebra U Z X Y p q t d)) = some D at he
  cases hR : eval R with
  | none => simp [hR] at he
  | some E =>
    cases hd : fastForecast eval B W U Z with
    | none => simp [hR,hd] at he
    | some F =>
      cases hp : fastPhi eval X with
      | none => simp [hR,hd,hp] at he
      | some P =>
        let Q := P.mul E.squareBox
        let T := zeroRatioBox E (integer 0)
        have he' : (if i = 0 then fastLossAlgebra U P Q T F
            else if i = 1 then firstJetAlgebra U Z X Y P Q T F
              else fastSecondAlgebra U Z X Y P Q T F) = D := by
          simpa [hR,hd,hp,Q,T] using he
        have hx := holds_sub hz (holds_mul ha hu)
        have hy := holds_add hz (holds_mul ha hu)
        have hP := fastPhi_sound hExp hx hp
        have hE := hExp (holds_neg (holds_mul (holds_mul ha hu) hz)) hR
        have hQ : Q.Holds (phi (z+a*u)) := by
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
        · exact firstJetAlgebra_sound hu hz hx hy hP hQ hT hd'
        · exact fastSecondAlgebra_sound hu hz hx hy hP hQ hT hd'

#print axioms factoredFastJet_sound
end MathProofs.SequentialRobustLearning
