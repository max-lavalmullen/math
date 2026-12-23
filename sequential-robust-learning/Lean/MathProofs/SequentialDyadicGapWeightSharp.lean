import MathProofs.SequentialDyadicGapWeight
import MathProofs.SequentialGaussianGapWeightSharpFraction

open Set
namespace MathProofs.SequentialRobustLearning
namespace DyadicBox

set_option maxHeartbeats 1400000

def intervalFractionEndpoint (A D E : DyadicBox) : Option DyadicBox := do
  let Den := A.add (D.mul E)
  let Den3 := Den.squareBox.mul Den
  if 0 < Den3.lo then pure (E.divPos Den3).clampNonneg else none

theorem intervalFractionEndpoint_sound {A D E V : DyadicBox} {a d e : ℝ}
    (ha : A.Holds a) (hd : D.Holds d) (he : E.Holds e)
    (ha₀ : 0 < a) (hd₀ : 0 ≤ d) (he₀ : 0 ≤ e)
    (hh : intervalFractionEndpoint A D E = some V) :
    V.Holds (e/(a+d*e)^3) := by
  unfold intervalFractionEndpoint at hh
  dsimp only at hh
  split at hh
  next hp =>
    rw [←Option.some.inj hh]
    apply holds_clampNonneg _ (by positivity)
    have h := holds_add ha (holds_mul hd he)
    simpa only [show (a+d*e)^3 = (a+d*e)^2*(a+d*e) by ring] using
      holds_divPos he (holds_mul (holds_squareBox h) h) hp
  next => cases hh

def gapWeightSharpMagLower (U W R E P : DyadicBox) : ℤ :=
  let A := (point W.hi).mul ((integer 1).add (point R.hi).squareBox)
  let D := (integer 1).sub (point W.lo)
  match intervalFractionEndpoint A D (point E.lo),intervalFractionEndpoint A D (point E.hi) with
  | some L, some H =>
    let K := point (max 0 (min L.lo H.lo))
    let N := ((U.mul P).mul (((integer 1).sub R.squareBox).squareBox)).mul (integer 2)
    (N.mul K).clampNonneg.lo
  | _, _ => 0

theorem gapWeightSharpMagLower_sound {U W R E P : DyadicBox} {b w u z : ℝ}
    (hu : U.Holds u) (hw : W.Holds w) (hw₀ : w ∈ Ioo 0 1) (hu₀ : 0 ≤ u)
    (hR : R.Holds (Real.exp (-(b*u*z))))
    (hE : E.Holds (2*Real.exp (-(b*u*z))*Real.exp (b^2*u^2/2)))
    (hP : P.Holds (phi z)) (hEL : 0 < E.lo) :
    (gapWeightSharpMagLower U W R E P : ℝ)/(scale:ℝ) ≤ -gapWeightJet b w u z := by
  let r := Real.exp (-(b*u*z))
  let e := 2*r*Real.exp (b^2*u^2/2)
  let a := W.upper*(1+R.upper^2)
  let d := 1-W.lower
  let A := (point W.hi).mul ((integer 1).add (point R.hi).squareBox)
  let D := (integer 1).sub (point W.lo)
  have h1 : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have h2 : (integer 2).Holds (2:ℝ) := by simpa using holds_integer 2
  have hA : A.Holds a := holds_mul (holds_point W.hi)
    (holds_add h1 (holds_squareBox (holds_point R.hi)))
  have hD : D.Holds d := holds_sub h1 (holds_point W.lo)
  have hra : 0 < r := Real.exp_pos _
  have hea : 0 < e := by dsimp [e]; positivity
  have hrh : 0 < R.upper := hra.trans_le hR.2
  have hA' : 0 < a := mul_pos (hw₀.1.trans_le hw.2) (by positivity)
  have hD' : 0 ≤ d := sub_nonneg.mpr (hw.1.trans hw₀.2.le)
  have hEL' : 0 < E.lower :=
    div_pos (by exact_mod_cast hEL) scaleR_pos
  have hEH' : 0 < E.upper := hea.trans_le hE.2
  have hDen : 0 < w*(1+r^2)+(1-w)*e :=
    add_pos (mul_pos hw₀.1 (by positivity)) (mul_pos (sub_pos.mpr hw₀.2) hea)
  have hDen' : w*(1+r^2)+(1-w)*e ≤ a+d*e := by
    apply add_le_add
    · exact mul_le_mul hw.2
        (add_le_add_left (pow_le_pow_left₀ hra.le hR.2 2) 1) (by positivity)
        (hw₀.1.trans_le hw.2).le
    · exact mul_le_mul_of_nonneg_right (sub_le_sub_left hw.1 1) hea.le
  have hn : 0 ≤ u*phi z*(1-r^2)^2*2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hu₀ (phi_pos _).le) (sq_nonneg _)) (by norm_num)
  change ((match intervalFractionEndpoint A D (point E.lo), intervalFractionEndpoint A D (point E.hi) with
    | some L, some H =>
      let K := point (max 0 (min L.lo H.lo))
      let N := ((U.mul P).mul (((integer 1).sub R.squareBox).squareBox)).mul (integer 2)
      (N.mul K).clampNonneg.lo
    | _, _ => 0 : ℤ) : ℝ)/(scale:ℝ) ≤ -gapWeightJet b w u z
  cases hL : intervalFractionEndpoint A D (point E.lo) with
  | none => simpa [hL] using neg_nonneg.mpr (gapWeightJet_nonpos (b := b) (z := z) hu₀ hw₀)
  | some L =>
    cases hH : intervalFractionEndpoint A D (point E.hi) with
    | none => simpa [hL,hH] using neg_nonneg.mpr (gapWeightJet_nonpos (b := b) (z := z) hu₀ hw₀)
    | some H =>
      let K := max 0 (min L.lo H.lo)
      let k := (K:ℝ)/(scale:ℝ)
      have hk : 0 ≤ k := div_nonneg (by exact_mod_cast le_max_left 0 (min L.lo H.lo)) scaleR_pos.le
      have hl := intervalFractionEndpoint_sound hA hD (holds_point E.lo) hA' hD' hEL'.le hL
      have hh := intervalFractionEndpoint_sound hA hD (holds_point E.hi) hA' hD' hEH'.le hH
      have hKL : k ≤ E.lower/(a+d*E.lower)^3 := by
        unfold k K
        push_cast
        rw [← max_div_div_right scaleR_pos.le,zero_div]
        apply max_le (by positivity)
        exact (div_le_div_of_nonneg_right (min_le_left _ _) scaleR_pos.le).trans hl.1
      have hKH : k ≤ E.upper/(a+d*E.upper)^3 := by
        unfold k K
        push_cast
        rw [← max_div_div_right scaleR_pos.le,zero_div]
        apply max_le (by positivity)
        exact (div_le_div_of_nonneg_right (min_le_right _ _) scaleR_pos.le).trans hh.1
      have hK := min_endpoint_le_gapWeight_fraction hA' hD' hEL' hE hk hKL hKH
      have hK' : k ≤ e/(w*(1+r^2)+(1-w)*e)^3 := hK.trans
        (div_le_div_of_nonneg_left hea.le (pow_pos hDen 3) (pow_le_pow_left₀ hDen.le hDen' 3))
      have hN := holds_mul (holds_mul (holds_mul hu hP)
        (holds_squareBox (holds_sub h1 (holds_squareBox hR)))) h2
      have h := holds_clampNonneg (holds_mul hN (holds_point K)) (mul_nonneg hn hk)
      refine h.1.trans ?_
      have htrue := mul_le_mul_of_nonneg_left hK' hn
      change _ ≤ -((-(u*phi z*(1-r^2)^2))*(2*e)/(w*(1+r^2)+(1-w)*e)^3)
      convert htrue using 1
      ring

#print axioms intervalFractionEndpoint_sound
#print axioms gapWeightSharpMagLower_sound
end DyadicBox
end MathProofs.SequentialRobustLearning
