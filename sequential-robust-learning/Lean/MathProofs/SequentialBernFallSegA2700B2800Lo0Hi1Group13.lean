import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 26 0 12 = some ⟨1377074161449647116132346017219665587,5770691948264528235287912731625534466⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 26 12 12 = some ⟨9222197187886290131997369605882872980,26206567485633239228215875468980604471⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 26 24 12 = some ⟨14317266825901961789482227680394672018,40068033132716331063993420325994516292⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk026_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 26 12 12 12 chunk026_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 26 0 12 24 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 27 0 12 = some ⟨760444727077450525753013321884420362,5491084787212246234664230636387402486⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 27 12 12 = some ⟨6065532377221442825236361894691830805,24159513813942750239678570338119682133⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 27 24 12 = some ⟨9365992880713810142690365860385599519,35594604051092955446892112126666326615⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk027_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 27 12 12 12 chunk027_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 27 0 12 24 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
