import MathProofs.SequentialDyadicGapShortLiteralCheckC
import MathProofs.SequentialDyadicGapShortLiteralCheckT
import MathProofs.SequentialDyadicGapShortLiteralCheckO
import MathProofs.SequentialDyadicGapShortLiteralCheckE
import MathProofs.SequentialDyadicGapShortLiteralCheckK
import MathProofs.SequentialDyadicGapShortLiteralCheckU
import MathProofs.SequentialDyadicGapShortLiteralCheckZ

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open Set DyadicBox

theorem lookup_valid {b w : ℝ} (hb : B.Holds b) (hw : W.Holds w) :
    lookup.Valid b w := by
  apply ZeroGapShortLookup.valid_of_replay hb hw
  · apply GridExpLookupSpan.valid_of_replay (by decide : 0 < 16) (by decide : 0 < 16)
      (by decide) (by decide) (by simpa [S] using holds_integer 6) (holds_neg hb)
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
end MathProofs.SequentialRobustLearning.GapShortLiterals
