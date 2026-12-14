import MathProofs.SequentialSlopeEntropyDivergenceW33
import MathProofs.SequentialGapEntropyCutoffW33
open Set
namespace MathProofs.SequentialRobustLearning.SlopeEntropyCutoffW33
noncomputable section
set_option maxHeartbeats 1600000
private theorem gapLike_bounds {b u z : ℝ} (hb : b ∈ Icc 0 (9/4)) (hu : u ∈ Icc 0 1)
    (hz : 0 ≤ z) :
    Real.exp (-3) ≤ gapLikelihood b u z ∧ gapLikelihood b u z ≤ Real.exp ((9/4)*z) ∧
      0 ≤ gapLikelihoodOdd b u z ∧ gapLikelihoodOdd b u z ≤ gapLikelihood b u z := by
  have hbU : b*u ≤ 9/4 := mul_le_mul hb.2 hu.2 hu.1 (by norm_num) |>.trans_eq (by ring)
  have hb₀ : 0 ≤ b*u := mul_nonneg hb.1 hu.1
  have haz : 0 ≤ b*u*z := mul_nonneg hb₀ hz
  have heL : Real.exp (-3) ≤ Real.exp (-(b^2*u^2/2)) := by
    apply Real.exp_le_exp.mpr
    have hs := mul_self_le_mul_self hb₀ hbU
    nlinarith only [hs,show b^2*u^2 = (b*u)*(b*u) by ring]
  have heU : Real.exp (-(b^2*u^2/2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hc : Real.cosh (b*u*z) ≤ Real.exp (b*u*z) := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -(b*u*z) ≤ b*u*z by linarith only [haz])
    linarith only [h]
  have hs : Real.sinh (b*u*z) ≤ Real.cosh (b*u*z) := by
    rw [Real.sinh_eq,Real.cosh_eq]
    linarith only [(Real.exp_pos (-(b*u*z))).le]
  have hl := mul_le_mul heL (Real.one_le_cosh (b*u*z)) (by norm_num) (Real.exp_pos _).le
  have hn := mul_nonneg (Real.exp_pos (-(b^2*u^2/2))).le (Real.sinh_nonneg_iff.mpr haz)
  have hU := (mul_le_mul heU hc (Real.cosh_pos _).le (by norm_num)).trans
    (by simpa only [one_mul] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbU hz))
  exact ⟨by simpa [gapLikelihood] using hl, hU, hn,
    mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le⟩

theorem slopeEntropyFlux_at_ten {b w u : ℝ}
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1) (hu : u ∈ Icc 0 1) :
    |slopeEntropyFlux b w u 10| ≤ (2:ℝ)/10^8 := by
  let L := gapLikelihood b u 10
  let S := gapLikelihoodOdd b u 10
  let M := gapMix w L
  let A := slopeLikeA b u 10
  let P := slopeLikeT b u 10
  let h := slopeEntropyLog w L
  let d := slopeEntropyLogD w L
  obtain ⟨hL₀,hL₁,hS₀,hSL⟩ := gapLike_bounds hb hu (by norm_num : (0:ℝ) ≤ 10)
  have hL : 0 < L := gapLikelihood_pos ..
  have hM : 0 < M := gapMix_pos hw hL
  have hLlo : Real.exp (-3) ≤ L := hL₀
  have hLhi : L ≤ Real.exp (45/2) := by convert hL₁ using 1 <;> norm_num
  have hs : 0 ≤ S := hS₀
  have hsL : S ≤ L := hSL
  have hMlo : Real.exp (-3) ≤ M := by
    have h := mul_le_mul_of_nonneg_left hLlo hw.1.le
    have hE := Real.exp_le_one_iff.mpr (by norm_num : (-3:ℝ) ≤ 0)
    have he := mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hw.2.le)
    unfold M gapMix
    nlinarith only [h,he]
  have hMhi : M ≤ Real.exp (45/2) := by
    have h := mul_le_mul_of_nonneg_left hLhi hw.1.le
    have hE := Real.one_le_exp (x := (45:ℝ)/2) (by norm_num)
    have he := mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hw.2.le)
    unfold M gapMix
    nlinarith only [h,he]
  have hlogL : |Real.log L| ≤ 45/2 := abs_le.mpr
    ⟨by linarith only [(Real.le_log_iff_exp_le hL).mpr hLlo],
      (Real.log_le_iff_le_exp hL).mpr hLhi⟩
  have hlogM : |Real.log M| ≤ 45/2 := abs_le.mpr
    ⟨by linarith only [(Real.le_log_iff_exp_le hM).mpr hMlo],
      (Real.log_le_iff_le_exp hM).mpr hMhi⟩
  have hh : |h| ≤ 45 := by
    unfold h slopeEntropyLog
    exact (abs_sub _ _).trans (by linarith only [hlogL,hlogM])
  have hh1 : |1+h| ≤ 46 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hh])
  have hd : d ∈ Icc 0 (1/L) := by
    unfold d slopeEntropyLogD
    change 0 ≤ 1/L-w/M ∧ 1/L-w/M ≤ 1/L
    have hML : w*L ≤ M := by unfold M gapMix; linarith only [hw.2]
    exact ⟨sub_nonneg.mpr ((div_le_div_iff₀ hM hL).mpr (by simpa using hML)),
      sub_le_self _ (div_nonneg hw.1.le hM.le)⟩
  have hSd : S*d ≤ 1 := by
    have h := mul_le_mul hsL hd.2 hd.1 hL.le
    rwa [mul_one_div_cancel hL.ne'] at h
  have hbu : b*u ≤ 9/4 := by
    simpa using mul_le_mul hb.2 hu.2 hu.1 (show 0 ≤ (9/4:ℝ) by norm_num)
  have hbu₀ : 0 ≤ b*u := mul_nonneg hb.1 hu.1
  have hA : |A| ≤ 13*L := by
    change |u*(10*S-b*u*L)| ≤ _
    rw [abs_mul,abs_of_nonneg hu.1]
    have h1 := abs_sub (10*S) (b*u*L)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hs),
      abs_of_nonneg (mul_nonneg hbu₀ hL.le)] at h1
    have h2 := mul_le_mul_of_nonneg_right hbu hL.le
    have hm : |10*S-b*u*L| ≤ 13*L := by linarith only [h1,h2,hsL,hL.le]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2 |>.trans hm
  have hT : |P| ≤ 29*L := by
    change |S+b*u*(10*L-b*u*S)| ≤ _
    have h1 := abs_sub (10*L) (b*u*S)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hL.le),
      abs_of_nonneg (mul_nonneg hbu₀ hs)] at h1
    have hbS := mul_le_mul hbu hsL hs (by norm_num : (0:ℝ) ≤ 9/4)
    have hm : |10*L-b*u*S| ≤ (49/4)*L := by linarith only [h1,hbS]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hs,abs_mul,abs_of_nonneg hbu₀]
    have hx := mul_le_mul hbu hm (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 9/4)
    linarith only [hx,hsL,hL.le]
  have hI : |slopeEntropyFluxInner b w u 10| ≤ 1500*L := by
    change |P*(1+h)+b*S*A*d-2*S*h| ≤ _
    have h1 : |P*(1+h)| ≤ (29*L)*46 := by
      rw [abs_mul]
      exact mul_le_mul hT hh1 (abs_nonneg _) (by positivity)
    have h2 : |b*S*A*d| ≤ (9/4)*(13*L) := by
      rw [show b*S*A*d = (b*(S*d))*A by ring,abs_mul,abs_of_nonneg (mul_nonneg hb.1 (mul_nonneg hs hd.1))]
      have hb1 : b*(S*d) ≤ 9/4 := (mul_le_of_le_one_right hb.1 hSd).trans hb.2
      exact mul_le_mul hb1 hA (abs_nonneg _) (by norm_num)
    have h3 : |2*S*h| ≤ 2*L*45 := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hs)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsL (by norm_num)) hh (abs_nonneg _) (by positivity)
    have he := (abs_sub (P*(1+h)+b*S*A*d) (2*S*h)).trans
      (add_le_add_right (abs_add_le _ _) _)
    linarith only [he,h1,h2,h3,hL.le]
  have hphi : phi 10 ≤ Real.exp (-50) := by
    have hr : 1 ≤ Real.sqrt (2*Real.pi) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    unfold phi
    convert div_le_self (Real.exp_nonneg (-50)) hr using 2 <;> norm_num
  unfold slopeEntropyFlux
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_pos (phi_pos _)]
  calc
    _ ≤ ((9/4)*Real.exp (-50))*(1500*Real.exp (45/2)) :=
      mul_le_mul (mul_le_mul hb.2 hphi (phi_pos _).le (by norm_num))
        (hI.trans (mul_le_mul_of_nonneg_left hLhi (by norm_num))) (abs_nonneg _) (by positivity)
    _ = 3375*Real.exp (-55/2) := by
      rw [show (9/4*Real.exp (-50))*(1500*Real.exp (45/2)) =
        (3375:ℝ)*(Real.exp (-50)*Real.exp (45/2)) by ring,←Real.exp_add]
      norm_num
    _ ≤ 3375*Real.exp (-27) := by gcongr; norm_num
    _ ≤ 3375*(3/8:ℝ)^27 := mul_le_mul_of_nonneg_left
      (by simpa only [Nat.cast_ofNat] using exp_neg_le_three_eighths_pow 27) (by norm_num)
    _ ≤ _ := by norm_num

#print axioms slopeEntropyFlux_at_ten
end
end MathProofs.SequentialRobustLearning.SlopeEntropyCutoffW33
