import MathProofs.SequentialDyadicShortLiteralCheckC
import MathProofs.SequentialDyadicShortLiteralCheckT
import MathProofs.SequentialDyadicShortLiteralCheckO
import MathProofs.SequentialDyadicShortLiteralCheckE
import MathProofs.SequentialDyadicShortLiteralCheckK
import MathProofs.SequentialDyadicShortLiteralCheckU
import MathProofs.SequentialDyadicShortLiteralCheckZ

namespace MathProofs.SequentialRobustLearning.ShortLiterals
open Set DyadicBox

theorem parameterBoxes {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    B.Holds b ∧ W.Holds w ∧ 0 ≤ b ∧ |b| ≤ 9/4 ∧ w ∈ Ioo (0:ℝ) 1 := by
  have hB : B.Holds b := holds_hull_between (by simpa using holds_ratio 2211 1000 (by norm_num))
      (by simpa using holds_ratio 2212 1000 (by norm_num)) hb.1 hb.2
  have hW : W.Holds w := holds_hull_between (by simpa using holds_ratio 47865 100000 (by norm_num))
      (by simpa using holds_ratio 47877 100000 (by norm_num)) hw.1 hw.2
  have hb0 := (by norm_num : (0:ℝ) ≤ 2211/1000).trans hb.1
  exact ⟨hB,hW,hb0,by rw [abs_of_nonneg hb0]; exact hb.2.trans (by norm_num),
    ⟨(by norm_num : (0:ℝ) < 47865/100000).trans_le hw.1,
      hw.2.trans_lt (by norm_num : (47877:ℝ)/100000 < 1)⟩⟩

theorem lookup_valid {b w : ℝ} (hb : B.Holds b) (hw : W.Holds w) :
    lookup.Valid b w := by
  apply ZeroShortLookup.valid_of_replay hb hw
  · apply GridExpLookupSpan.valid_of_replay (by decide : 0 < 15) (by decide : 0 < 14)
      (by decide) (by decide) (by simpa [S] using holds_ratio 11 2 (by norm_num)) (holds_neg hb)
    · exact checkedC
    · intro j β
      simpa only [offsetDecode_encode] using checkedT j (offsetEncode β)
    · intro k α
      simpa only [offsetDecode_encode] using checkedO k (offsetEncode α)
    · intro α β
      simpa only [offsetDecode_encode] using checkedE (offsetEncode α) (offsetEncode β)
  · intro p
    rcases p with ⟨j,α⟩
    simpa only [offsetDecode_encode] using checkedK j (offsetEncode α)
  · intro p
    rcases p with ⟨j,α⟩
    simpa only [offsetDecode_encode] using checkedU j (offsetEncode α)
  · intro q
    rcases q with ⟨k,β⟩
    simpa only [offsetDecode_encode] using checkedZ k (offsetEncode β)

#print axioms lookup_valid
end MathProofs.SequentialRobustLearning.ShortLiterals
