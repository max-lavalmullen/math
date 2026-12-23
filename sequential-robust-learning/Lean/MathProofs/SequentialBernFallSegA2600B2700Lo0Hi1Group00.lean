import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 0 12 = some ⟨-221411900873071546282958866970442,523968894610767206606834906705336⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 12 12 = some ⟨-1153675450175068269777544108566698,2843911958173444057687487626185637⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 24 12 = some ⟨-2569649552450025653813876241654627,6431281828104165609200786758020186⟩ := by decide +kernel
theorem chunk000_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 36 12 = some ⟨-4022700403537264355635497970573190,10167826608579549549828442617954504⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk000_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 24 12 12 chunk000_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 12 12 24 chunk000_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 0 0 12 36 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 0 12 = some ⟨-728955495113615291567512183352809,3370049049576276210035220251668429⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 12 12 = some ⟨-1169117049897688842237870758813368,18268470945541877564825019761909288⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 24 12 = some ⟨-204608150474660763405194333854216,41360629524015587354752807467082053⟩ := by decide +kernel
theorem chunk001_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 36 12 = some ⟨421230721744538572534898283058610,65553242995791541888538549867883865⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk001_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 24 12 12 chunk001_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 12 12 24 chunk001_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 1 0 12 36 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
