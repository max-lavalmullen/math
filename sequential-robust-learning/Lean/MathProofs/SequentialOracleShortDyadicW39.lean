import MathProofs.SequentialOracleShortQuadW39
import MathProofs.SequentialDyadicShiftRiskCoreW38
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1300000

def dyadicOracleSechW39 (eval : DyadicBox → Option DyadicBox) (T Z : DyadicBox) :
    Option DyadicBox := do
  let R ← eval (T.mul Z).neg
  let E ← eval ((T.squareBox.divInt 2).neg)
  let G ← fastPhi eval Z
  let H := (integer 1).add R.squareBox
  let D := ((integer 2).mul R).divPos H
  some ((G.mul E).mul (D.squareBox.mul D))

theorem dyadicOracleSech_sound_w39 {eval : DyadicBox → Option DyadicBox}
    (he : ExpSound eval) {T Z F : DyadicBox} {t z : ℝ}
    (ht : T.Holds t) (hz : Z.Holds z) (h : dyadicOracleSechW39 eval T Z = some F) :
    F.Holds (oracleSechDensity t z) := by
  unfold dyadicOracleSechW39 at h
  cases hr : eval (T.mul Z).neg with
  | none => simp [hr] at h
  | some R =>
    cases he' : eval (T.squareBox.divInt 2).neg with
    | none => simp [hr,he'] at h
    | some E =>
      cases hg : fastPhi eval Z with
      | none => simp [hr,he',hg] at h
      | some G =>
        simp only [hr,he',hg] at h
        rw [←Option.some.inj h]
        have hH : 0 < ((integer 1).add R.squareBox).lo := by
          change 0 < 1*scale+max 0 ((R.mul R).lo)
          have hM := le_max_left 0 (R.mul R).lo
          have hs : 0 < scale := by norm_num [scale]
          omega
        let r := Real.exp (-(t*z))
        have rP : 0 < r := Real.exp_pos _
        have hR : R.Holds r := he (holds_neg (holds_mul ht hz)) hr
        have hE := he (holds_neg (holds_divInt (holds_squareBox ht) (show (0:ℤ) < 2 by decide))) he'
        have hG := fastPhi_sound he hz hg
        have hD := holds_divPos (holds_mul (holds_integer 2) hR)
          (holds_add (holds_integer 1) (holds_squareBox hR)) hH
        have hS : (2*r)/(1+r^2) = (Real.cosh (t*z))⁻¹ := by
          have hh : Real.cosh (t*z) * (2*r)=1+r^2 := by
            unfold r
            rw [Real.cosh_eq]
            have hP : Real.exp (t*z)*Real.exp (-(t*z)) = 1 := by
              rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
            linear_combination hP
          field_simp [(Real.cosh_pos (t*z)).ne',show (1:ℝ)+r^2 ≠ 0 by positivity]
          nlinarith only [hh]
        have hEq : ((2:ℤ):ℝ)*r/(↑(1:ℤ)+r^2) = (Real.cosh (t*z))⁻¹ := by
          exact_mod_cast hS
        rw [hEq] at hD
        have hh := holds_mul (holds_mul hG hE) (holds_mul (holds_squareBox hD) hD)
        norm_num at hh
        have hF : phi z * Real.exp (-(t^2/2)) *
          ((Real.cosh (t*z)^2)⁻¹ * (Real.cosh (t*z))⁻¹) = oracleSechDensity t z := by
          simp [oracleSechDensity,oracleE,div_eq_mul_inv,pow_succ,mul_assoc]
        rw [hF] at hh
        exact hh

def dyadicOraclePrefixNormW39 (eval : DyadicBox → Option DyadicBox) (A U Z : DyadicBox) :
    Option DyadicBox := do
  let V ← dyadicOracleSechW39 eval (A.mul U) Z
  some ((((integer 2).mul A.squareBox.squareBox).mul (U.squareBox.mul U)).mul V)

theorem dyadicOraclePrefixNorm_sound_w39 {eval : DyadicBox → Option DyadicBox}
    (he : ExpSound eval) {A U Z F : DyadicBox} {a u z : ℝ}
    (ha : A.Holds a) (hu : U.Holds u) (hz : Z.Holds z)
    (h : dyadicOraclePrefixNormW39 eval A U Z = some F) :
    F.Holds (oraclePrefixNormW39 a u z) := by
  unfold dyadicOraclePrefixNormW39 at h
  cases hV : dyadicOracleSechW39 eval (A.mul U) Z with
  | none => simp [hV] at h
  | some D =>
    simp only [hV] at h
    rw [←Option.some.inj h]
    have H := holds_mul
      (holds_mul (holds_mul (holds_integer 2) (holds_squareBox (holds_squareBox ha)))
        (holds_mul (holds_squareBox hu) hu))
      (dyadicOracleSech_sound_w39 he (holds_mul ha hu) hz hV)
    unfold oraclePrefixNormW39
    convert H using 1 <;> push_cast <;> ring

#print axioms dyadicOracleSech_sound_w39
#print axioms dyadicOraclePrefixNorm_sound_w39
end MathProofs.SequentialRobustLearning
