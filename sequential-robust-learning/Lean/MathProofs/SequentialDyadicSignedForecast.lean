import MathProofs.SequentialDyadicShiftEngine

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000
abbrev ExpSound (eval : DyadicBox → Option DyadicBox) : Prop :=
  ∀ {Y R : DyadicBox} {y : ℝ}, Y.Holds y → eval Y = some R → R.Holds (Real.exp y)

private theorem forecast_nonneg {b w u z : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (hw : w ∈ Ioo 0 1) : 0 ≤ saddleForecast b w (u^2) z := by
  have hk : 0 ≤ (1-w)/w*Real.exp (b^2*u^2/2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
  have hr : Real.exp (-(b*u*z)) ∈ Icc (0:ℝ) 1 := by
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hb hu) hz))
  linarith [saddleForecast_eq_exp_ratio b w u z hu hw,zeroRiskRatio_nonneg hr hk]

theorem signedForecast_sound {B W U Z D : DyadicBox} {b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox} (hExp : ExpSound eval)
    (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (hb' : 0 ≤ b) (hw' : w ∈ Ioo 0 1) (hu' : 0 ≤ u)
    (he : signedForecast eval B W U Z = some D) :
    D.Holds (saddleForecast b w (u^2) z) := by
  unfold signedForecast at he
  split at he
  next hL =>
    have hz0 : 0 ≤ z := (div_nonneg (by exact_mod_cast hL) scaleR_pos.le).trans hz.1
    exact fastForecast_sound hExp hb hw hu hz hb' hw' hu' hz0 he
  next hL =>
    split at he
    next hR =>
      have hz0 : z ≤ 0 := hz.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hR) scaleR_pos.le)
      cases hn : fastForecast eval B W U Z.neg with
      | none => simp [hn] at he
      | some N =>
        have hD : N.neg = D := by simpa [hn] using he
        have hN := fastForecast_sound hExp hb hw hu (holds_neg hz) hb' hw' hu' (neg_nonneg.mpr hz0) hn
        rw [saddleForecast_odd] at hN
        simpa only [hD,neg_neg] using holds_neg hN
    next hR =>
      cases hl : fastForecast eval B W U Z.neg.clampNonneg with
      | none => simp [hl] at he
      | some L =>
        cases hr : fastForecast eval B W U Z.clampNonneg with
        | none => simp [hl,hr] at he
        | some R =>
          have hD : L.neg.hull R = D := by simpa [hl,hr] using he
          have hZ0 : Z.Holds 0 := by
            exact ⟨div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hL) scaleR_pos.le,
              div_nonneg (by exact_mod_cast le_of_not_ge hR) scaleR_pos.le⟩
          have hN0 := fastForecast_sound hExp hb hw hu
            (holds_clampNonneg (by simpa using holds_neg hZ0) le_rfl) hb' hw' hu' le_rfl hl
          have hP0 := fastForecast_sound hExp hb hw hu (holds_clampNonneg hZ0 le_rfl)
            hb' hw' hu' le_rfl hr
          have hzF : saddleForecast b w (u^2) 0 = 0 := by simp [saddleForecast]
          rw [hzF] at hN0 hP0
          rw [←hD]
          by_cases h : 0 ≤ z
          · have hP := fastForecast_sound hExp hb hw hu (holds_clampNonneg hz h)
              hb' hw' hu' h hr
            exact holds_hull_between (holds_neg hN0) hP
              (by simpa using forecast_nonneg hb' hu' h hw') le_rfl
          · have hn : 0 ≤ -z := neg_nonneg.mpr (le_of_not_ge h)
            have hN := fastForecast_sound hExp hb hw hu (holds_clampNonneg (holds_neg hz) hn)
              hb' hw' hu' hn hl
            rw [saddleForecast_odd] at hN
            have hN' : L.neg.Holds (saddleForecast b w (u^2) z) := by simpa using holds_neg hN
            exact holds_hull_between hN' hP0 le_rfl (by
              have hS := forecast_nonneg hb' hu' hn hw'
              rw [saddleForecast_odd] at hS
              linarith)


#print axioms signedForecast_sound
end MathProofs.SequentialRobustLearning
