import MathProofs.SequentialGaussianShiftRiskW38
import MathProofs.SequentialDyadicFineResidualW38
import MathProofs.SequentialDyadicBernsteinQuadW36

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1200000

def absBoxRiskW38 (D : DyadicBox) : DyadicBox :=
  if 0 ≤ D.lo then D else if D.hi ≤ 0 then D.neg else (D.hull D.neg).clampNonneg

theorem holds_absBoxRisk_w38 {D : DyadicBox} {x : ℝ} (h : D.Holds x) :
    (absBoxRiskW38 D).Holds |x| := by
  unfold absBoxRiskW38
  split
  next hL =>
    have hx : 0 ≤ x := (div_nonneg (by exact_mod_cast hL) scaleR_pos.le).trans h.1
    simpa only [abs_of_nonneg hx] using h
  next =>
    split
    next hU =>
      have hx : x ≤ 0 := h.2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hU) scaleR_pos.le)
      simpa only [abs_of_nonpos hx] using holds_neg h
    next =>
      by_cases hx : 0 ≤ x
      · simpa only [abs_of_nonneg hx] using holds_clampNonneg (hull_carries_left (B:=D.neg) h) hx
      · have hy : x ≤ 0 := le_of_not_ge hx
        simpa only [abs_of_nonpos hy] using holds_clampNonneg (hull_carries_right (A:=D)
          (holds_neg h)) (neg_nonneg.mpr hy)

def oraclePosRiskW38 (eval : DyadicBox → Option DyadicBox) (A U V : DyadicBox) : Option DyadicBox := do
  let R ← eval (((A.mul U).mul V).neg)
  pure ((ratio 1 2).mul (zeroRatioBox R (integer 0)))

theorem oraclePosRisk_sound_w38 {A U V D : DyadicBox} {a u v : ℝ}
    {eval : DyadicBox → Option DyadicBox} (he : ExpSound eval)
    (ha : A.Holds a) (hu : U.Holds u) (hv : V.Holds v)
    (ha0 : 0 ≤ a) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (h : oraclePosRiskW38 eval A U V = some D) :
    D.Holds (gaussianOracle a (u^2) v) := by
  let P := ((A.mul U).mul V).neg
  unfold oraclePosRiskW38 at h
  change (eval P >>= fun R ↦ some ((ratio 1 2).mul (zeroRatioBox R (integer 0)))) = some D at h
  cases hj : eval P with
  | none => simp [hj] at h
  | some R =>
    simp only [hj,Option.bind_some] at h
    rw [←Option.some.inj h]
    have hp := he (holds_neg (holds_mul (holds_mul ha hu) hv)) hj
    have hR : Real.exp (-(a*u*v)) ∈ Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (mul_nonneg ha0 hu0) hv0))⟩
    have hK : (integer 0).Holds (0:ℝ) := by simpa using holds_integer 0
    have ht := zeroRatioBox_sound hp hK hR (by norm_num : (0:ℝ) ≤ 0)
    have hH : (ratio 1 2).Holds ((1:ℝ)/2) := by simpa using holds_ratio 1 2 (by decide)
    have hc := holds_mul hH ht
    rw [gaussianOracle,Real.sqrt_sq hu0,tanh_eq_zeroRiskRatio]
    convert hc using 1 <;> ring

def shiftRiskBranchW38 (eval : DyadicBox → Option DyadicBox) (A B W U V : DyadicBox) :
    Option DyadicBox := do
  let m := absBoxRiskW38 V
  let D ← oraclePosRiskW38 eval A U m
  let F ← fastForecast eval B W U m
  pure ((D.sub F).squareBox)

theorem shiftRiskBranch_sound_w38 {A B W U V D : DyadicBox} {a b w u v : ℝ}
    {eval : DyadicBox → Option DyadicBox} (he : ExpSound eval)
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hv : V.Holds v)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hu0 : 0 ≤ u) (hw0 : w ∈ Ioo 0 1)
    (h : shiftRiskBranchW38 eval A B W U V = some D) :
    D.Holds ((saddleRiskDiffW38 a b w (u^2) v)^2) := by
  let m := absBoxRiskW38 V
  have hm := holds_absBoxRisk_w38 hv
  unfold shiftRiskBranchW38 at h
  change (oraclePosRiskW38 eval A U m >>= fun X ↦
    fastForecast eval B W U m >>= fun Y ↦ some ((X.sub Y).squareBox)) = some D at h
  cases hx : oraclePosRiskW38 eval A U m with
  | none => simp [hx] at h
  | some X =>
    cases hy : fastForecast eval B W U m with
    | none => simp [hx,hy] at h
    | some Y =>
      simp only [hx,hy,Option.bind_some] at h
      rw [←Option.some.inj h]
      have hX := oraclePosRisk_sound_w38 he ha hu hm ha0 hu0 (abs_nonneg _) hx
      have hY := fastForecast_sound he hb hw hu hm hb0 hw0 hu0 (abs_nonneg _) hy
      have E : ((X.sub Y).squareBox).Holds ((saddleRiskDiffW38 a b w (u^2) |v|)^2) :=
        holds_squareBox (holds_sub hX hY)
      rcases le_total 0 v with ht|ht
      · simpa only [abs_of_nonneg ht] using E
      · simpa only [abs_of_nonpos ht,saddleRiskDiff_odd_w38,neg_sq] using E

def shiftRiskCoreW38 (eval : DyadicBox → Option DyadicBox) (A B W U Z : DyadicBox) :
    Option DyadicBox := do
  let P ← shiftRiskBranchW38 eval A B W U (Z.add (A.mul U))
  let Q ← shiftRiskBranchW38 eval A B W U (Z.neg.add (A.mul U))
  let F ← fastPhi eval Z
  pure ((((integer 2).mul U).mul F).mul (P.add Q))

theorem shiftRiskCore_sound_w38 {A B W U Z D : DyadicBox} {a b w u z : ℝ}
    {eval : DyadicBox → Option DyadicBox} (he : ExpSound eval)
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u) (hz : Z.Holds z)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hu0 : 0 ≤ u) (hw0 : w ∈ Ioo 0 1)
    (h : shiftRiskCoreW38 eval A B W U Z = some D) :
    D.Holds (shiftedRiskKernelW38 a b w u z) := by
  unfold shiftRiskCoreW38 at h
  cases hp : shiftRiskBranchW38 eval A B W U (Z.add (A.mul U)) with
  | none => simp [hp] at h
  | some P =>
    cases hq : shiftRiskBranchW38 eval A B W U (Z.neg.add (A.mul U)) with
    | none => simp [hp,hq] at h
    | some Q =>
      cases hf : fastPhi eval Z with
      | none => simp [hp,hq,hf] at h
      | some F =>
        simp only [hp,hq,hf,Option.bind_some] at h
        rw [←Option.some.inj h]
        have hP := shiftRiskBranch_sound_w38 he ha hb hw hu (holds_add hz (holds_mul ha hu))
          ha0 hb0 hu0 hw0 hp
        have hQ := shiftRiskBranch_sound_w38 he ha hb hw hu (holds_add (holds_neg hz) (holds_mul ha hu))
          ha0 hb0 hu0 hw0 hq
        have hF := fastPhi_sound he hz hf
        exact holds_mul (holds_mul (holds_mul (holds_integer 2) hu) hF) (holds_add hP hQ)

#print axioms shiftRiskCore_sound_w38
end MathProofs.SequentialRobustLearning
