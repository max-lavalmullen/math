import MathProofs.SequentialEntropyWeightPrefixW34

open Set
namespace MathProofs.SequentialRobustLearning.EntropyWeightW34
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

noncomputable section
private theorem prefixAggregate : addBoxes (fun j ↦ rows (liftPrefix j)) (List.finRange 52) = ⟨321131440041216152248464320608630913122,324291671465776729644643247366338751135⟩ := by
  decide +kernel

theorem weight_integral_of_prefix_rows {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (hRows : ∀ j : Fin 52, weightSumBoxes B W (obsTile (liftPrefix j)) = some (rows (liftPrefix j))) :
    (943:ℝ)/1000 ≤ ∫ z in (0:ℝ)..10, entropyWeightDensity b w z := by
  have hB : B.Holds b := holds_hull_between (holds_ratio 2211 1000 (by decide))
    (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : W.Holds w := holds_hull_between (holds_ratio 47865 100000 (by decide))
    (holds_ratio 47877 100000 (by decide)) hw.1 hw.2
  have hB₀ : b ∈ Icc 0 (9/4) := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hW₀ : w ∈ Ioo 0 1 := ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have hW₁ : (10:ℝ)/21 ≤ w := by linarith [hw.1]
  have hW₂ : w ≤ 1/2 := by linarith [hw.2]
  have h := weightPrefix_sound hB hW hRows
  rw [prefixAggregate] at h
  change (⟨321131440041216152248464320608630913122,324291671465776729644643247366338751135⟩ : DyadicBox).Holds (compositePanelRule 0 (26/5) 52 (entropyWeightDensity b w)) at h
  have hL := h.1
  norm_num [DyadicBox.lower,DyadicBox.scale] at hL
  have hE := (abs_le.mp (entropyWeightRule_prefix_error hB₀ hW₀ hW₁ hW₂)).1
  linarith only [hL,hE,prefix_le_full (b:=b) hW₀]

#print axioms weight_integral_of_prefix_rows
end

end MathProofs.SequentialRobustLearning.EntropyWeightW34
