import MathProofs.SequentialEndpointGapMarginsW34

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1700000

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

theorem appendix_wide_gap_margins_of_weight_bound
    (hK : ∀ w ∈ Icc ((47865:ℝ)/100000) (47877/100000),
        (943:ℝ)/1000 ≤ ∫ z in (0:ℝ)..10, entropyWeightDensity (2211/1000) w z)
    {b : ℝ} (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000)) :
    (165/10^8 < contactDifference b (47865/100000)) ∧
    (contactDifference b (47877/100000) < -(126/10^8)) := by
  let a : ℝ := 2211/1000
  let l : ℝ := 47865/100000
  let r : ℝ := 47877/100000
  let w : ℝ := 4787015/10000000
  have hA : 0 < a := by norm_num [a]
  have hbb : 0 < b := hA.trans_le hb.1
  have hbl : b^2 ≤ (2212/1000:ℝ)^2 := pow_le_pow_left₀ hbb.le hb.2 2
  have hL := gap_secant_of_entropy_integral (b:=a) (l:=l) (r:=w) (K:=943/1000)
    (by norm_num [a]) (by norm_num [l]) (by norm_num [l,w]) (by norm_num [w])
    (fun x hx ↦ hK x ⟨hx.1,hx.2.trans (by norm_num [w,r])⟩)
  have hR := gap_secant_of_entropy_integral (b:=a) (l:=w) (r:=r) (K:=943/1000)
    (by norm_num [a]) (by norm_num [w]) (by norm_num [w,r]) (by norm_num [r])
    (fun x hx ↦ hK x ⟨(by norm_num [l,w] : l ≤ w).trans hx.1,hx.2⟩)
  have aL := GapShortLiterals.first_endpoint_gap_certified
  have aR := first_endpoint_gap_upper_of_rows GapShortLiterals.firstEndpointRows
  change (718:ℝ)/10^10 < contactDifference a w at aL
  change contactDifference a w < (904:ℝ)/10^10 at aR
  change 943/1000*(w-l)-16/10^9 ≤ a^2*(contactDifference a l-contactDifference a w) at hL
  change 943/1000*(r-w)-16/10^9 ≤ a^2*(contactDifference a w-contactDifference a r) at hR
  have tL := gapTimeScaling_transport hA hb.1 (w:=l) (by norm_num [l])
  have tR := gapTimeScaling_transport hA hb.1 (w:=r) (by norm_num [r])
  change b^2 * contactDifference b l =
    a^2 * contactDifference a l + (∫ s in a..b, s*endpointGap l s) at tL
  change b^2 * contactDifference b r =
    a^2 * contactDifference a r + (∫ s in a..b, s*endpointGap r s) at tR
  have qL := (scaled_increment_bounds hb (w:=l) (by norm_num [l])).1
  have qR := (scaled_increment_bounds hb (w:=r) (by norm_num [r])).2
  change -(2212/10^9:ℝ) ≤ (∫ s in a..b, s*endpointGap l s) at qL
  change (∫ s in a..b, s*endpointGap r s) ≤ (37604/10^9:ℝ) at qR
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg b)
    change b^2*(165/10^8) < b^2*contactDifference b l
    norm_num [a,w,l] at hL aL tL qL hbl ⊢
    linarith only [hbl,hL,aL,tL,qL]
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg b)
    change b^2*contactDifference b r < b^2*(-(126/10^8))
    norm_num [a,w,r] at hR aR tR qR hbl ⊢
    linarith only [hbl,hR,aR,tR,qR]

#print axioms appendix_wide_gap_margins_of_weight_bound
end
end MathProofs.SequentialRobustLearning
