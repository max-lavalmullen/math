import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 0 12 = some ⟨-9983308646487910079099154942620799999,3217229431002372649933214531776442020⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 12 12 = some ⟨-28086932606857027106245559263615075101,958665595649933900994003057524887360⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 24 12 = some ⟨-16456427166736297461989369293061373463,1894116502160556279582015350072894997⟩ := by decide +kernel
theorem chunk036_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 36 12 = some ⟨2060366247102291369714873338813687100,9838675463663816008158020737017485032⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk036_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 24 12 12 chunk036_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 12 12 24 chunk036_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 36 0 12 36 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 0 12 = some ⟨-11962701117945271208111302527867111912,2149650054770524994342623867616625690⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 12 12 = some ⟨-33896208237363945438357900658512611365,-3132293095532320550741181182281028720⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 24 12 = some ⟨-21065655949357711327453577723227687461,-1817643204820433975966038330647654960⟩ := by decide +kernel
theorem chunk037_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 36 12 = some ⟨368536653978892643520832910574550900,7896462526476800451971813885683453074⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk037_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 24 12 12 chunk037_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 12 12 24 chunk037_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 37 0 12 36 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
