import MathProofs.SequentialDyadicDarboux
import MathProofs.SequentialDyadicStableForecast
import MathProofs.SequentialDyadicZeroReplay

/-! Stable ratio-based oracle and forecast intervals for the first risk jet. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1000000

theorem tanh_eq_zeroRiskRatio (x : ℝ) :
    Real.tanh x = zeroRiskRatio (Real.exp (-x)) 0 := by
  have hA : 0 < Real.exp x := Real.exp_pos _
  have hB : 0 < Real.exp (-x) := Real.exp_pos _
  have hP : Real.exp x * Real.exp (-x) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,zeroRiskRatio]
  simp only [mul_zero,zero_mul,add_zero]
  field_simp [hA.ne',hB.ne', (add_pos hA hB).ne',show (1:ℝ)+Real.exp (-x)^2 ≠ 0 by positivity]
  linear_combination 2 * Real.exp (-x) * hP

theorem oracleJet₁_eq_tanh (k a : ℝ) :
    oracleJet₁ k a = k/2 * (1-(Real.tanh (k*a))^2) := by
  unfold oracleJet₁
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (k*a)).ne']

private theorem negativePhase_exp_unit {a u z : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    Real.exp (-(a*u*z)) ∈ Icc (0:ℝ) 1 := by
  refine ⟨Real.exp_nonneg _,?_⟩
  rw [←Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha hu) hz))

def stableOracleTanh (A U Z : DyadicBox) : Option DyadicBox :=
  (expChecked (((A.mul U).mul Z).neg)).map (fun r ↦ zeroRatioBox r (integer 0))

theorem stableOracleTanh_sound {A U Z D : DyadicBox} {a u z : ℝ}
    (ha : A.Holds a) (hu : U.Holds u) (hz : Z.Holds z)
    (ha' : 0 ≤ a) (hu' : 0 ≤ u) (hz' : 0 ≤ z)
    (he : stableOracleTanh A U Z = some D) :
    D.Holds (Real.tanh (u*z*a)) := by
  let P := ((A.mul U).mul Z).neg
  cases h : expChecked P with
  | none =>
    have h0 : (expChecked P).map _ = some D := he
    simp [h] at h0
  | some R =>
    have h0 : (expChecked P).map _ = some D := he
    have hD : zeroRatioBox R (integer 0) = D := by simpa [h] using h0
    rw [←hD,show u*z*a = a*u*z by ring,tanh_eq_zeroRiskRatio]
    apply zeroRatioBox_sound (holds_expChecked (holds_neg (holds_mul (holds_mul ha hu) hz)) h)
    · simpa using holds_integer 0
    · exact negativePhase_exp_unit ha' hu' hz'
    · exact le_rfl

def stableForecast (B W U Z : DyadicBox) : Option DyadicBox := do
  let r ← expChecked (((B.mul U).mul Z).neg)
  let x := B.mul U
  let t ← expChecked ((x.mul x).divInt 2)
  if 0 < W.lo then
    pure ((zeroRatioBox r (((integer 1).sub W |>.divPos W).mul t)).divInt 2)
  else none

theorem stableForecast_sound {B W U Z D : DyadicBox} {b w u z : ℝ}
    (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (hb' : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu' : 0 ≤ u) (hz' : 0 ≤ z)
    (he : stableForecast B W U Z = some D) :
    D.Holds (saddleForecast b w (u^2) z) := by
  let P := ((B.mul U).mul Z).neg
  let T := (((B.mul U).mul (B.mul U)).divInt 2)
  change (do let r ← expChecked P; let t ← expChecked T
             if 0 < W.lo then pure ((zeroRatioBox r (((integer 1).sub W |>.divPos W).mul t)).divInt 2)
             else none) = some D at he
  cases hR : expChecked P with
  | none => simp [hR] at he
  | some R =>
    cases hT : expChecked T with
    | none => simp [hR,hT] at he
    | some S =>
      simp only [hR,hT,Option.bind_some] at he
      split at he
      next hW =>
        have hD := Option.some.inj he
        rw [←hD]
        have hP := holds_expChecked (holds_neg (holds_mul (holds_mul hb hu) hz)) hR
        have hX := holds_mul hb hu
        have hS := holds_expChecked (holds_divInt (holds_mul hX hX) (d := 2) (by decide)) hT
        have hS' : S.Holds (Real.exp (b^2*u^2/2)) := by
          convert hS using 2
          · push_cast
            ring
        have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
        have hK := holds_mul (holds_divPos (holds_sub h1 hw) hw hW) hS'
        have hK' : 0 ≤ (1-w)/w*Real.exp (b^2*u^2/2) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hw'.2.le) hw'.1.le) (Real.exp_nonneg _)
        have h := holds_divInt (zeroRatioBox_sound hP hK (negativePhase_exp_unit hb' hu' hz') hK') (d := 2) (by decide)
        have hE := saddleForecast_eq_exp_ratio b w u z hu' hw'
        have H : zeroRiskRatio (Real.exp (-(b*u*z))) ((1-w)/w*Real.exp (b^2*u^2/2)) / 2 = saddleForecast b w (u^2) z := by
          linarith only [hE]
        simpa only [Int.cast_ofNat,H] using h
      next => cases he


namespace DyadicBox

def squareBox (A : DyadicBox) : DyadicBox := (A.mul A).clampNonneg

theorem holds_squareBox {A : DyadicBox} {a : ℝ} (ha : A.Holds a) :
    A.squareBox.Holds (a^2) := by
  exact holds_clampNonneg (by simpa only [pow_two] using holds_mul ha ha) (sq_nonneg a)

def stablePhi (X : DyadicBox) : Option DyadicBox :=
  (expChecked (X.squareBox.neg.divInt 2)).map (fun F ↦ gaussianNormBox.mul F)

theorem stablePhi_sound {X D : DyadicBox} {x : ℝ} (hx : X.Holds x)
    (he : stablePhi X = some D) : D.Holds (phi x) := by
  let P := X.squareBox.neg.divInt 2
  cases h : expChecked P with
  | none =>
    have hf : (expChecked P).map _ = some D := he
    simp [h] at hf
  | some F =>
    have hf : (expChecked P).map _ = some D := he
    have hD : gaussianNormBox.mul F = D := by simpa [h] using hf
    rw [←hD]
    have hS := holds_divInt (holds_neg (holds_squareBox hx)) (d := 2) (by decide)
    simpa only [phi,div_eq_mul_inv,mul_comm,Int.cast_ofNat] using
      holds_mul holds_gaussianNormBox (holds_expChecked hS h)

end DyadicBox

def firstJetAlgebra (U Z X Y P Q T D : DyadicBox) : DyadicBox :=
  let df := (T.divInt 2).sub D
  let dv := ((U.mul Z).divInt 2).mul ((integer 1).sub T.squareBox)
  let m₀ := P.add Q
  let m₁ := U.mul ((X.mul P).sub (Y.mul Q))
  ((integer 2).mul U).mul ((m₁.mul df.squareBox).add ((((integer 2).mul m₀).mul df).mul dv))

theorem firstJetAlgebra_sound {U Z X Y P Q T D : DyadicBox} {a b w u z : ℝ}
    (hu : U.Holds u) (hz : Z.Holds z) (hx : X.Holds (z-a*u)) (hy : Y.Holds (z+a*u))
    (hp : P.Holds (phi (z-a*u))) (hq : Q.Holds (phi (z+a*u)))
    (ht : T.Holds (Real.tanh (u*z*a))) (hd : D.Holds (saddleForecast b w (u^2) z)) :
    (firstJetAlgebra U Z X Y P Q T D).Holds (realAppendixKernel 1 a b w u z) := by
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hdf := holds_sub (holds_divInt ht (d := 2) (by decide)) hd
  have hdv := holds_mul (holds_divInt (holds_mul hu hz) (d := 2) (by decide))
    (holds_sub h1 (holds_squareBox ht))
  have hm₀ := holds_add hp hq
  have hm₁ := holds_mul hu (holds_sub (holds_mul hx hp) (holds_mul hy hq))
  have H := holds_mul (holds_mul h2 hu)
    (holds_add (holds_mul hm₁ (holds_squareBox hdf))
      (holds_mul (holds_mul (holds_mul h2 hm₀) hdf) hdv))
  unfold firstJetAlgebra
  convert H using 1
  unfold realAppendixKernel
  norm_num [positiveLossJet,lossJet₁,observationJet₀,observationJet₁,shiftedPhi,shiftedPhi₁,
    oracleJet₀,oracleJet₁_eq_tanh]
  ring <;> simp

def stableFirstJet (A B W U Z : DyadicBox) : Option DyadicBox := do
  let t ← stableOracleTanh A U Z
  let d ← stableForecast B W U Z
  let x := Z.sub (A.mul U)
  let y := Z.add (A.mul U)
  let p ← x.stablePhi
  let q ← y.stablePhi
  pure (firstJetAlgebra U Z x y p q t d)

theorem stableFirstJet_sound {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (ha' : 0 ≤ a) (hb' : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu' : 0 ≤ u) (hz' : 0 ≤ z)
    (he : stableFirstJet A B W U Z = some D) :
    D.Holds (realAppendixKernel 1 a b w u z) := by
  let X := Z.sub (A.mul U)
  let Y := Z.add (A.mul U)
  unfold stableFirstJet at he
  cases ht : stableOracleTanh A U Z with
  | none => simp [ht] at he
  | some T =>
    cases hf : stableForecast B W U Z with
    | none => simp [ht,hf] at he
    | some F =>
      change (do let t ← stableOracleTanh A U Z; let d ← stableForecast B W U Z
                 let p ← X.stablePhi; let q ← Y.stablePhi
                 pure (firstJetAlgebra U Z X Y p q t d)) = some D at he
      cases hp : X.stablePhi with
      | none => simp [ht,hf,hp] at he
      | some P =>
        cases hq : Y.stablePhi with
        | none => simp [ht,hf,hp,hq] at he
        | some Q =>
          have hD : firstJetAlgebra U Z X Y P Q T F = D := by simpa [ht,hf,hp,hq] using he
          rw [←hD]
          have hx := holds_sub hz (holds_mul ha hu)
          have hy := holds_add hz (holds_mul ha hu)
          exact firstJetAlgebra_sound hu hz hx hy (stablePhi_sound hx hp) (stablePhi_sound hy hq)
            (stableOracleTanh_sound ha hu hz ha' hu' hz' ht) (stableForecast_sound hb hw hu hz hb' hw' hu' hz' hf)

#print axioms stableFirstJet_sound

#print axioms stableOracleTanh_sound
#print axioms stableForecast_sound
end MathProofs.SequentialRobustLearning
