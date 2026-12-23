import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 22 0 12 = some ⟨-3544045763951670561599893014780848387,-1867700967686122501749317139211150927⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 22 12 12 = some ⟨-19567198332819569828995762483881985462,-13230332632534267573630805832314957677⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 22 24 12 = some ⟨-40561039792968208390605531030621203571,-29278051452577218070019490564684308265⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk022_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 22 12 12 12 chunk022_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 22 0 12 24 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 23 0 12 = some ⟨-3923155738603727419549113401091792245,-2125572784180245188912206211765028723⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 23 12 12 = some ⟨-21875065787369195313892384031812909570,-14801171850716365283100591398414285149⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 23 24 12 = some ⟨-45598048162714325497319841775871060728,-32708903975938419051089449214317762402⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk023_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 23 12 12 12 chunk023_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 23 0 12 24 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
