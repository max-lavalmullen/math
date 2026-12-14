import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 0 12 = some ⟨-71290708901992028043444420415655404,7605313403644820836494882438687104728⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 12 12 = some ⟨2515242806176094873373990413958865859,23138731053104757198299744380520525458⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 24 12 = some ⟨7212750338214474442788700846984751512,24403588974286126020651732854417861517⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 36 12 = some ⟨9720200980547123343526612007703425718,20185302368220642056391255307545613896⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk030_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 24 12 12 chunk030_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 12 12 24 chunk030_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 30 0 12 36 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 0 12 = some ⟨-1350039392145183435375746969723705246,7124683162704827124503260102928550553⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 12 12 = some ⟨-1440672314004308017436531389615782916,20158228087111432629240899093033319057⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 24 12 = some ⟨4074786601663371281887627867676656466,20867381538533890174191785281162852793⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 36 12 = some ⟨8692526669525027229333345281935824974,18612073612311516216414708163630608251⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk031_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 24 12 12 chunk031_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 12 12 24 chunk031_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 31 0 12 36 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
