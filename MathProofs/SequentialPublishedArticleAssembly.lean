import MathProofs.SequentialPublishedMainAssembly
import MathProofs.SequentialComparisonConditional

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- The exact main assertion suffices for the exact published comparison:
once the remaining signs are checked, the same certificate closes both. -/
theorem publishedComparisonClaim_of_publishedMainClaim
    (H : publishedMainClaim) : publishedComparisonClaim := by
  obtain ⟨_,hV,b,w,hb,hw,hR,_,hUnique,_,_,_,_⟩ := H
  have hb₀ := (by norm_num : (0:ℝ) < 2211/1000).trans hb.1
  have hw' : w ∈ Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ) < 47865/100000).trans hw.1,hw.2.trans (by norm_num)⟩
  let ν := compactTwoPointPrior b w hb₀.le ⟨hw'.1.le,hw'.2.le⟩
  have hRep : scaledGaussianPrior ν = twoPointPrior b w :=
    scaledGaussianPrior_compactTwoPoint b w hb₀.le ⟨hw'.1.le,hw'.2.le⟩
  have hpos : 0 < gaussianValue := (by norm_num : (0:ℝ) < 2850/100000).trans hV.1
  have hOpt := ((hUnique (twoPointPrior b w)).mpr rfl).2
  have hE : gaussianBayes (twoPointPrior b w) = saddleForecast b w :=
    funext (fun s ↦ funext (fun z ↦ gaussianBayes_twoPointPrior b w s z hw'.1 hw'.2))
  have h0 : J 0 b w = gaussianValue := by
    unfold gaussianBayesValue at hOpt
    rw [hE, integral_twoPointPrior b w hw'.1.le hw'.2.le] at hOpt
    change (1-w)*J 0 b w+w*J b b w = gaussianValue at hOpt
    rw [hR.1] at hOpt
    linarith only [hOpt]
  exact publishedComparisonClaim_of_contact_saddle ν hb₀ hw' hRep hpos h0 (hR.1.trans h0)

#print axioms publishedComparisonClaim_of_publishedMainClaim
end
end MathProofs.SequentialRobustLearning

