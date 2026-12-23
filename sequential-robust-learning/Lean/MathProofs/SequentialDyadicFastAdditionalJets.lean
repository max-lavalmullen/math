import MathProofs.SequentialDyadicSignedForecast

/-! Fast independent interval algebra for the zeroth and second actual
Gaussian risk jets. Exponential evaluation is abstract and separately checked. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem oracleJet₂_eq_tanh (k a : ℝ) :
    oracleJet₂ k a = -(k^2) * Real.tanh (k*a) * (1-Real.tanh (k*a)^2) := by
  have hC := Real.cosh_sq_sub_sinh_sq (k*a)
  unfold oracleJet₂
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (k*a)).ne']

def fastLossAlgebra (U P Q T D : DyadicBox) : DyadicBox :=
  ((integer 2).mul U).mul ((P.add Q).mul (((T.divInt 2).sub D).squareBox))

theorem fastLossAlgebra_sound {U P Q T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hp : P.Holds (phi (z-a*u))) (hq : Q.Holds (phi (z+a*u)))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (fastLossAlgebra U P Q T D).Holds (realAppendixKernel 0 a b w u z) := by
  have H := holds_mul (holds_mul (holds_integer 2) hu)
    (holds_mul (holds_add hp hq) (holds_squareBox (holds_sub (holds_divInt ht (d := 2) (by decide)) hd)))
  unfold fastLossAlgebra
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₀,observationJet₀,shiftedPhi,oracleJet₀]
  ring <;> simp

def fastSecondAlgebra (U Z X Y P Q T D : DyadicBox) : DyadicBox :=
  let k := U.mul Z
  let one := integer 1
  let two := integer 2
  let four := integer 4
  let h := one.sub T.squareBox
  let d := (T.divInt 2).sub D
  let v := (k.divInt 2).mul h
  let v₂ := (((k.squareBox).mul T).mul h).neg
  let m₀ := P.add Q
  let m₁ := U.mul ((X.mul P).sub (Y.mul Q))
  let m₂ := U.squareBox.mul (((X.squareBox.sub one).mul P).add ((Y.squareBox.sub one).mul Q))
  (two.mul U).mul ((m₂.mul d.squareBox).add
    ((((four.mul m₁).mul d).mul v).add ((two.mul m₀).mul (v.squareBox.add (d.mul v₂)))))

theorem fastSecondAlgebra_sound {U Z X Y P Q T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u)) (hy : Y.Holds (z+a*u))
    (hp : P.Holds (phi (z-a*u))) (hq : Q.Holds (phi (z+a*u)))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (fastSecondAlgebra U Z X Y P Q T D).Holds (realAppendixKernel 2 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have h4 : (integer 4).Holds (4:ℝ) := by simpa using holds_integer 4
  have hk := holds_mul hu hz
  have hh := holds_sub h1 (holds_squareBox ht)
  have hD := holds_sub (holds_divInt ht (d := 2) (by decide)) hd
  have hv := holds_mul (holds_divInt hk (d := 2) (by decide)) hh
  have hv₂ := holds_neg (holds_mul (holds_mul (holds_squareBox hk) ht) hh)
  have hm₀ := holds_add hp hq
  have hm₁ := holds_mul hu (holds_sub (holds_mul hx hp) (holds_mul hy hq))
  have hm₂ := holds_mul (holds_squareBox hu)
    (holds_add (holds_mul (holds_sub (holds_squareBox hx) h1) hp)
      (holds_mul (holds_sub (holds_squareBox hy) h1) hq))
  have H := holds_mul (holds_mul h2 hu) (holds_add (holds_mul hm₂ (holds_squareBox hD))
    (holds_add (holds_mul (holds_mul (holds_mul h4 hm₁) hD) hv)
      (holds_mul (holds_mul h2 hm₀) (holds_add (holds_squareBox hv) (holds_mul hD hv₂)))))
  unfold fastSecondAlgebra
  convert H using 1
  norm_num [realAppendixKernel,positiveLossJet,lossJet₂,observationJet₀,observationJet₁,observationJet₂,
    shiftedPhi,shiftedPhi₁,shiftedPhi₂,oracleJet₀,oracleJet₁_eq_tanh,oracleJet₂_eq_tanh]
  ring <;> simp

def fastExtraJet (second : Bool) (eval : DyadicBox → Option DyadicBox) (A B W U Z : DyadicBox) :
    Option DyadicBox := do
  let t ← fastOracleTanh eval A U Z
  let d ← fastForecast eval B W U Z
  let x := Z.sub (A.mul U)
  let y := Z.add (A.mul U)
  let p ← fastPhi eval x
  let q ← fastPhi eval y
  pure (if second then fastSecondAlgebra U Z x y p q t d else fastLossAlgebra U p q t d)

theorem fastExtraJet_sound (second : Bool) {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu0 : 0 ≤ u) (hz0 : 0 ≤ z)
    (he : fastExtraJet second eval A B W U Z = some D) :
    D.Holds (realAppendixKernel (if second then 2 else 0) a b w u z) := by
  let X := Z.sub (A.mul U)
  let Y := Z.add (A.mul U)
  change (do let t ← fastOracleTanh eval A U Z; let d ← fastForecast eval B W U Z
             let p ← fastPhi eval X; let q ← fastPhi eval Y
             pure (if second then fastSecondAlgebra U Z X Y p q t d else fastLossAlgebra U p q t d)) = some D at he
  cases ht : fastOracleTanh eval A U Z with
  | none => simp [ht] at he
  | some T =>
    cases hd : fastForecast eval B W U Z with
    | none => simp [ht,hd] at he
    | some E =>
      cases hp : fastPhi eval X with
      | none => simp [ht,hd,hp] at he
      | some P =>
        cases hq : fastPhi eval Y with
        | none => simp [ht,hd,hp,hq] at he
        | some Q =>
          have hD : (if second then fastSecondAlgebra U Z X Y P Q T E else fastLossAlgebra U P Q T E) = D := by
            simpa [ht,hd,hp,hq] using he
          have hx := holds_sub hz (holds_mul ha hu)
          have hy := holds_add hz (holds_mul ha hu)
          have hp' := fastPhi_sound hExp hx hp
          have hq' := fastPhi_sound hExp hy hq
          have ht' := fastOracleTanh_sound hExp ha hu hz ha0 hu0 hz0 ht
          have hd' := fastForecast_sound hExp hb hw hu hz hb0 hw' hu0 hz0 hd
          rw [←hD]
          cases second
          · exact fastLossAlgebra_sound hu hp' hq' ht' hd'
          · exact fastSecondAlgebra_sound hu hz hx hy hp' hq' ht' hd'

#print axioms fastExtraJet_sound
end MathProofs.SequentialRobustLearning
