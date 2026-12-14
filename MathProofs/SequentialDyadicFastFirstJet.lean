import MathProofs.SequentialDyadicNearZero

/-! The jet evaluator is independent of the exponential backend. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1100000

private theorem fastNegPhase_exp_unit {a u z : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    Real.exp (-(a*u*z)) ∈ Icc (0:ℝ) 1 := by
  refine ⟨Real.exp_nonneg _,?_⟩
  rw [←Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha hu) hz))

def fastOracleTanh (eval : DyadicBox → Option DyadicBox) (A U Z : DyadicBox) : Option DyadicBox :=
  (eval (((A.mul U).mul Z).neg)).map (fun r ↦ zeroRatioBox r (integer 0))

theorem fastOracleTanh_sound {A U Z D : DyadicBox} {a u z : ℝ}
    {eval : DyadicBox → Option DyadicBox}
    (hExp : ∀ {Y R : DyadicBox} {y : ℝ}, Y.Holds y → eval Y = some R → R.Holds (Real.exp y))
    (ha : A.Holds a) (hu : U.Holds u) (hz : Z.Holds z)
    (ha' : 0 ≤ a) (hu' : 0 ≤ u) (hz' : 0 ≤ z)
    (he : fastOracleTanh eval A U Z = some D) :
    D.Holds (Real.tanh (u*z*a)) := by
  let P := ((A.mul U).mul Z).neg
  cases h : eval P with
  | none =>
    have h0 : (eval P).map _ = some D := he
    simp [h] at h0
  | some R =>
    have h0 : (eval P).map _ = some D := he
    have hD : zeroRatioBox R (integer 0) = D := by simpa [h] using h0
    rw [←hD,show u*z*a = a*u*z by ring,tanh_eq_zeroRiskRatio]
    apply zeroRatioBox_sound (hExp (holds_neg (holds_mul (holds_mul ha hu) hz)) h)
    · simpa using holds_integer 0
    · exact fastNegPhase_exp_unit ha' hu' hz'
    · exact le_rfl

def fastForecast (eval : DyadicBox → Option DyadicBox) (B W U Z : DyadicBox) : Option DyadicBox := do
  let r ← eval (((B.mul U).mul Z).neg)
  let x := B.mul U
  let t ← eval ((x.mul x).divInt 2)
  if 0 < W.lo then
    pure ((zeroRatioBox r (((integer 1).sub W |>.divPos W).mul t)).divInt 2)
  else none

theorem fastForecast_sound {B W U Z D : DyadicBox} {b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox}
    (hExp : ∀ {Y R : DyadicBox} {y : ℝ}, Y.Holds y → eval Y = some R → R.Holds (Real.exp y))
    (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (hb' : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu' : 0 ≤ u) (hz' : 0 ≤ z)
    (he : fastForecast eval B W U Z = some D) :
    D.Holds (saddleForecast b w (u^2) z) := by
  let P := ((B.mul U).mul Z).neg
  let T := (((B.mul U).mul (B.mul U)).divInt 2)
  change (do let r ← eval P; let t ← eval T
             if 0 < W.lo then pure ((zeroRatioBox r (((integer 1).sub W |>.divPos W).mul t)).divInt 2)
             else none) = some D at he
  cases hR : eval P with
  | none => simp [hR] at he
  | some R =>
    cases hT : eval T with
    | none => simp [hR,hT] at he
    | some S =>
      simp only [hR,hT,Option.bind_some] at he
      split at he
      next hW =>
        have hD := Option.some.inj he
        rw [←hD]
        have hP := hExp (holds_neg (holds_mul (holds_mul hb hu) hz)) hR
        have hX := holds_mul hb hu
        have hS := hExp (holds_divInt (holds_mul hX hX) (d := 2) (by decide)) hT
        have hS' : S.Holds (Real.exp (b^2*u^2/2)) := by
          convert hS using 2
          · push_cast
            ring
        have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
        have hK := holds_mul (holds_divPos (holds_sub h1 hw) hw hW) hS'
        have hK' : 0 ≤ (1-w)/w*Real.exp (b^2*u^2/2) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hw'.2.le) hw'.1.le) (Real.exp_nonneg _)
        have h := holds_divInt (zeroRatioBox_sound hP hK (fastNegPhase_exp_unit hb' hu' hz') hK') (d := 2) (by decide)
        have hE := saddleForecast_eq_exp_ratio b w u z hu' hw'
        have H : zeroRiskRatio (Real.exp (-(b*u*z))) ((1-w)/w*Real.exp (b^2*u^2/2)) / 2 = saddleForecast b w (u^2) z := by
          linarith only [hE]
        simpa only [Int.cast_ofNat,H] using h
      next => cases he


def fastPhi (eval : DyadicBox → Option DyadicBox) (X : DyadicBox) : Option DyadicBox :=
  (eval (X.squareBox.neg.divInt 2)).map (fun F ↦ gaussianNormBox.mul F)

theorem fastPhi_sound {X D : DyadicBox} {x : ℝ}
    {eval : DyadicBox → Option DyadicBox}
    (hExp : ∀ {Y R : DyadicBox} {y : ℝ}, Y.Holds y → eval Y = some R → R.Holds (Real.exp y))
    (hx : X.Holds x) (he : fastPhi eval X = some D) : D.Holds (phi x) := by
  let P := X.squareBox.neg.divInt 2
  cases h : eval P with
  | none =>
    have hf : (eval P).map _ = some D := he
    simp [h] at hf
  | some F =>
    have hf : (eval P).map _ = some D := he
    have hD : gaussianNormBox.mul F = D := by simpa [h] using hf
    rw [←hD]
    have hS := holds_divInt (holds_neg (holds_squareBox hx)) (d := 2) (by decide)
    simpa only [phi,div_eq_mul_inv,mul_comm,Int.cast_ofNat] using
      holds_mul holds_gaussianNormBox (hExp hS h)

def fastFirstJet (eval : DyadicBox → Option DyadicBox) (A B W U Z : DyadicBox) : Option DyadicBox := do
  let t ← fastOracleTanh eval A U Z
  let d ← fastForecast eval B W U Z
  let x := Z.sub (A.mul U)
  let y := Z.add (A.mul U)
  let p ← fastPhi eval x
  let q ← fastPhi eval y
  pure (firstJetAlgebra U Z x y p q t d)

theorem fastFirstJet_sound {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox}
    (hExp : ∀ {Y R : DyadicBox} {y : ℝ}, Y.Holds y → eval Y = some R → R.Holds (Real.exp y))
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (ha' : 0 ≤ a) (hb' : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu' : 0 ≤ u) (hz' : 0 ≤ z)
    (he : fastFirstJet eval A B W U Z = some D) :
    D.Holds (realAppendixKernel 1 a b w u z) := by
  let X := Z.sub (A.mul U)
  let Y := Z.add (A.mul U)
  unfold fastFirstJet at he
  cases ht : fastOracleTanh eval A U Z with
  | none => simp [ht] at he
  | some T =>
    cases hf : fastForecast eval B W U Z with
    | none => simp [ht,hf] at he
    | some F =>
      change (do let t ← fastOracleTanh eval A U Z; let d ← fastForecast eval B W U Z
                 let p ← fastPhi eval X; let q ← fastPhi eval Y
                 pure (firstJetAlgebra U Z X Y p q t d)) = some D at he
      cases hp : fastPhi eval X with
      | none => simp [ht,hf,hp] at he
      | some P =>
        cases hq : fastPhi eval Y with
        | none => simp [ht,hf,hp,hq] at he
        | some Q =>
          have hD : firstJetAlgebra U Z X Y P Q T F = D := by simpa [ht,hf,hp,hq] using he
          rw [←hD]
          have hx := holds_sub hz (holds_mul ha hu)
          have hy := holds_add hz (holds_mul ha hu)
          exact firstJetAlgebra_sound hu hz hx hy (fastPhi_sound hExp hx hp) (fastPhi_sound hExp hy hq)
            (fastOracleTanh_sound hExp ha hu hz ha' hu' hz' ht) (fastForecast_sound hExp hb hw hu hz hb' hw' hu' hz' hf)


#print axioms fastFirstJet_sound
end MathProofs.SequentialRobustLearning
