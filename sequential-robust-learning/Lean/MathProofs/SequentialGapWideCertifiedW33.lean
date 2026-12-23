import MathProofs.SequentialGapEndpointW33Certified
import MathProofs.SequentialGapWeightSharpenedCertified
import MathProofs.SequentialDyadicGapShortCertified
import MathProofs.SequentialGapWeightEndpointAux

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

private theorem anchor_gap :
    contactDifference (2211/1000) (4787015/10000000) ∈
      Ioo ((718:ℝ)/10^10) (904/10^10) :=
  ⟨GapShortLiterals.first_endpoint_gap_certified,
    first_endpoint_gap_upper_of_rows GapShortLiterals.firstEndpointRows⟩

private theorem scaled_increment_bounds {b w : ℝ}
    (hb : b ∈ Icc (2211/1000) (2212/1000))
    (hw : w ∈ Icc (47865/100000) (47877/100000)) :
    -(2212/10^9 : ℝ) ≤ (∫ s in (2211:ℝ)/1000..b, s * endpointGap w s) ∧
      (∫ s in (2211:ℝ)/1000..b, s * endpointGap w s) ≤ (37604/10^9 : ℝ) := by
  let a : ℝ := 2211/1000
  let f : ℝ → ℝ := fun s ↦ s * endpointGap w s
  have hA : 0 < a := by norm_num [a]
  have hW : w ∈ Ioo 0 1 := ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hl : a ≤ b := hb.1
  have hI := gapScaled_segment_intervalIntegrable hA hl hW
  have hlength : b-a ≤ 1/1000 := by linarith [hb.2]
  have hlow : ∀ s ∈ Icc a b, -(2212/10^6 : ℝ) ≤ f s := by
    intro s hs
    have hs₀ : 0 ≤ s := hA.le.trans hs.1
    have hsu : s ≤ 2212/1000 := hs.2.trans hb.2
    have hF := (EndpointW33.endpointGap_certified ⟨hs.1,hsu⟩ hw).1.le
    have hmul := mul_le_mul_of_nonneg_left hF hs₀
    dsimp [f]
    linarith only [hmul,hsu]
  have hhigh : ∀ s ∈ Icc a b, f s ≤ (37604/10^6 : ℝ) := by
    intro s hs
    have hs₀ : 0 ≤ s := hA.le.trans hs.1
    have hsu : s ≤ 2212/1000 := hs.2.trans hb.2
    have hF := (EndpointW33.endpointGap_certified ⟨hs.1,hsu⟩ hw).2.le
    have hmul := mul_le_mul_of_nonneg_left hF hs₀
    dsimp [f]
    linarith only [hmul,hsu]
  have hL := intervalIntegral.integral_mono_on hl
    (intervalIntegrable_const (c := -(2212/10^6 : ℝ))) hI hlow
  have hU := intervalIntegral.integral_mono_on hl hI
    (intervalIntegrable_const (c := (37604/10^6 : ℝ))) hhigh
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hL hU
  constructor <;> linarith only [hL,hU,hlength]

/-- Unconditional wide signs for the physical risk gap, certified with one
anchor and 128 observation cells rather than two strength grids. -/
theorem wide_gap_pair_certified {b : ℝ} (hb : b ∈ Icc (2211/1000) (2212/1000)) :
    0 < contactDifference b (47865/100000) ∧ contactDifference b (47877/100000) < 0 := by
  let a : ℝ := 2211/1000
  have ha : 0 < a := by norm_num [a]
  have hbpos : 0 < b := ha.trans_le hb.1
  have hWL := WeightSharpened.gapWeight_uniformSecant_certified
    (b := a) (l := (47865:ℝ)/100000) (r := (4787015:ℝ)/10000000)
    (by norm_num [a]) (by norm_num) (by norm_num) (by norm_num)
  have hWR := WeightSharpened.gapWeight_uniformSecant_certified
    (b := a) (l := (4787015:ℝ)/10000000) (r := (47877:ℝ)/100000)
    (by norm_num [a]) (by norm_num) (by norm_num) (by norm_num)
  change contactDifference a (4787015/10000000) - contactDifference a (47865/100000) ≤ _ at hWL
  change contactDifference a (47877/100000) - contactDifference a (4787015/10000000) ≤ _ at hWR
  have hAL : (728:ℝ)/10^8 < contactDifference a (47865/100000) := by
    have h := anchor_gap.1
    change (718:ℝ)/10^10 < contactDifference a (4787015/10000000) at h
    linarith only [h,hWL]
  have hAR : contactDifference a (47877/100000) < -(949:ℝ)/10^8 := by
    have h := anchor_gap.2
    change contactDifference a (4787015/10000000) < (904:ℝ)/10^10 at h
    linarith only [h,hWR]
  have hL := gapTimeScaling_transport (w := (47865:ℝ)/100000) ha hb.1 (by norm_num)
  have hR := gapTimeScaling_transport (w := (47877:ℝ)/100000) ha hb.1 (by norm_num)
  change b^2 * contactDifference b (47865/100000) =
    a^2 * contactDifference a (47865/100000) +
      ∫ s in a..b, s * endpointGap (47865/100000) s at hL
  change b^2 * contactDifference b (47877/100000) =
    a^2 * contactDifference a (47877/100000) +
      ∫ s in a..b, s * endpointGap (47877/100000) s at hR
  have hLI := (scaled_increment_bounds hb (w := (47865:ℝ)/100000) (by norm_num)).1
  have hUI := (scaled_increment_bounds hb (w := (47877:ℝ)/100000) (by norm_num)).2
  have p : 0 < b^2 := pow_pos hbpos 2
  change -(2212/10^9 : ℝ) ≤ (∫ s in a..b, s * endpointGap (47865/100000) s) at hLI
  change (∫ s in a..b, s * endpointGap (47877/100000) s) ≤ (37604/10^9 : ℝ) at hUI
  norm_num [a] at hL hR hLI hUI hAL hAR
  have pos : 0 < b^2 * contactDifference b (47865/100000) := by
    linarith only [hL,hLI,hAL]
  have neg : b^2 * contactDifference b (47877/100000) < 0 := by
    linarith only [hR,hUI,hAR]
  exact ⟨pos_of_mul_pos_right pos p.le, neg_of_mul_neg_right neg p.le⟩

theorem wide_equalizer_bracket_certified (b : Ioi (0:ℝ))
    (hb : (b:ℝ) ∈ Icc (2211/1000) (2212/1000)) :
    equalizerWeight b ∈ Ioo (47865/100000) (47877/100000) :=
  equalizerWeight_between b (by norm_num) (by norm_num)
    (wide_gap_pair_certified hb).1 (wide_gap_pair_certified hb).2

#print axioms wide_gap_pair_certified
#print axioms wide_equalizer_bracket_certified
end
end MathProofs.SequentialRobustLearning
