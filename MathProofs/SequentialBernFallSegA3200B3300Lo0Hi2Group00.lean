import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 0 12 = some ⟨-935871245236876308903652531757400,2792336590362448904102969447972728⟩ := by decide +kernel
theorem chunk000_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 12 12 = some ⟨-4631493724725461257025080303648300,14160329237367861630304921351182352⟩ := by decide +kernel
theorem chunk000_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 24 12 = some ⟨-7646641874022824603468186545088639,23593502628455438454615106611100192⟩ := by decide +kernel
theorem chunk000_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 36 12 = some ⟨-7241064605927203325270170042189802,22378946998510727238790989826834892⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk000_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 24 12 12 chunk000_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 12 12 24 chunk000_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 0 0 12 36 chunk000_00 h01
  exact h00
theorem chunk001_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 0 12 = some ⟨-317417938329003181464468499036291,18910541607343037851495186771292897⟩ := by decide +kernel
theorem chunk001_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 12 12 = some ⟨2240371834624234204596848041508569,95454680951371037599998748403435006⟩ := by decide +kernel
theorem chunk001_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 24 12 = some ⟨4470493537981200055423098407378870,158696183211056887092385498230214605⟩ := by decide +kernel
theorem chunk001_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 36 12 = some ⟨4401363038606487960301957226840435,149900804785799231997840934982377332⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk001_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 24 12 12 chunk001_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 12 12 24 chunk001_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 1 0 12 36 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
