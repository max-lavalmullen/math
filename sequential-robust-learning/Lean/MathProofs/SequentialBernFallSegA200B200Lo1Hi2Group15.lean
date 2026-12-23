import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 0 12 = some ⟨-54709662085681182692332279520371815997,-43029086046889271347532696656367031839⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 12 12 = some ⟨-58283402760011288099824650493288601353,-46054999766839339433738373773756918914⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 24 12 = some ⟨-54375540621945055322781776798563801786,-43286337244115204495230459797396510275⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 36 12 = some ⟨-45314219053165095017620517747921989317,-36106886523394358541228749838416518950⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk030_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 24 12 12 chunk030_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 12 12 24 chunk030_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 30 0 12 36 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 0 12 = some ⟨-59387509759191550830642820511997008643,-46884330689385897010540928630092130142⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 12 12 = some ⟨-62859528762177866870555648499191393093,-50205930226933206549128008235059274271⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 24 12 = some ⟨-58807880596079137239723182925724170190,-47048689264120693371039544483839031427⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 36 12 = some ⟨-48972099106469979922935804568788358848,-39211765463730768487119514108381359121⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk031_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 24 12 12 chunk031_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 12 12 24 chunk031_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 31 0 12 36 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
