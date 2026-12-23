import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk084_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 0 12 = some ⟨-298148858273223397472030495674479451740,-222565862643610150435835788796879122792⟩ := by decide +kernel
theorem chunk084_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 12 12 = some ⟨-370013036569295611789307187518475640156,-287960743659696577804399297546569346463⟩ := by decide +kernel
theorem chunk084_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 24 12 = some ⟨-375717442615628626365328840387192223224,-304721409868025706962255095520418715293⟩ := by decide +kernel
theorem chunk084_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 36 12 = some ⟨-321399595071169978215618520680805002400,-265938337800068097826635157822946628637⟩ := by decide +kernel

theorem row084 : row 84 = some (R 84) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk084_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 24 12 12 chunk084_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 12 12 24 chunk084_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 84 0 12 36 chunk084_00 h01
  exact h00
theorem chunk085_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 0 12 = some ⟨-296850957071661083984968931523367939465,-218814096275726405786792102857539378149⟩ := by decide +kernel
theorem chunk085_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 12 12 = some ⟨-369625812967569494573282010310299614347,-287152635952429491124941109305073616988⟩ := by decide +kernel
theorem chunk085_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 24 12 = some ⟨-380755956735103755452885709496426981424,-305410618789740085002595018052782120465⟩ := by decide +kernel
theorem chunk085_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 36 12 = some ⟨-325916883013600671733027637064087399089,-268658412755471096096575229801542351919⟩ := by decide +kernel

theorem row085 : row 85 = some (R 85) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk085_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 24 12 12 chunk085_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 12 12 24 chunk085_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 85 0 12 36 chunk085_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
