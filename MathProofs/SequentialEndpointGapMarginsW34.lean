import MathProofs.SequentialEntropyRightCenterSharpW34
import MathProofs.SequentialEntropyWeightTransferW34
import MathProofs.SequentialGapWideCertifiedW33

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1800000

theorem appendix_endpoint_gap_margins_of_weight_bound
    (hK : ∀ b ∈ Icc ((2211:ℝ)/1000) (2212/1000),
      ∀ w ∈ Icc ((47865:ℝ)/100000) (47877/100000),
        (943:ℝ)/1000 ≤ ∫ z in (0:ℝ)..10, entropyWeightDensity b w z) :
    (718/10^10 < contactDifference (2211/1000) (4787015/10000000)) ∧
    (contactDifference (2211/1000) (4787024/10000000) < -(789/10^10)) ∧
    (788/10^10 < contactDifference (2212/1000) (4787196/10000000)) ∧
    (contactDifference (2212/1000) (4787206/10000000) < -(913/10^10)) := by
  have sec {b l r : ℝ} (hb : b ∈ Icc (2211/1000) (2212/1000))
      (hl : (47865:ℝ)/100000 ≤ l) (hr : r ≤ (47877:ℝ)/100000)
      (hlr : l ≤ r) :
      (943:ℝ)/1000*(r-l)-16/10^9 ≤ b^2*(contactDifference b l-contactDifference b r) :=
    gap_secant_of_entropy_integral ⟨by linarith [hb.1],by linarith [hb.2]⟩
      (by linarith only [hl]) hlr (by linarith only [hr])
      (fun w hw ↦ hK b hb w ⟨hl.trans hw.1,hw.2.trans hr⟩)
  have hL := sec (b:=2211/1000) (l:=4787015/10000000) (r:=4787024/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl := first_endpoint_gap_upper_of_rows GapShortLiterals.firstEndpointRows
  change contactDifference (2211/1000) (4787015/10000000) < 904/10^10 at hl
  have hRlo := sec (b:=2212/1000) (l:=4787196/10000000) (r:=4787201/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hRhi := sec (b:=2212/1000) (l:=4787201/10000000) (r:=4787206/10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs := EntropyRightCenterW33.center_gap_entropy_sharp
  change contactDifference (2212/1000) (4787201/10000000) ∈ Ioo (-(9/10^9)) (-(3/10^9)) at hs
  have hLow := hs.1
  have hHigh := hs.2
  have hFirst := GapShortLiterals.first_endpoint_gap_certified
  change (718:ℝ)/10^10 < contactDifference (2211/1000) (4787015/10000000) at hFirst
  norm_num at hFirst
  norm_num at hL hRlo hRhi hLow hHigh hl ⊢
  exact ⟨hFirst, by linarith only [hL,hl],
    by linarith only [hLow,hRlo], by linarith only [hHigh,hRhi]⟩

#print axioms appendix_endpoint_gap_margins_of_weight_bound
end
end MathProofs.SequentialRobustLearning
