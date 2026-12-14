import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 0 12 = some ⟨1615680328836712239464566912365598479,3214474643702757065064109162257137689⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 12 12 = some ⟨10956948745573140110218264485309020040,18057562551852922248456208139582408224⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 24 12 = some ⟨23185590928558358569229850965290879809,37056796958929489561385491452656798503⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 36 12 = some ⟨31037634531800787072763982483314226993,49842103838767400977197616442416262152⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk028_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 24 12 12 chunk028_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 12 12 24 chunk028_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 28 0 12 36 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 0 12 = some ⟨1714412369100224915303636207410089811,3341018849986280926721883417336652558⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 12 12 = some ⟨11379865791181180701422485371402088884,18723922818962367851404222755976902538⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 24 12 = some ⟨23717441782194679896400348113417548354,38364060060399286976411354375892457618⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 36 12 = some ⟨31528022111435075092897037868916943705,50845396010632874698929215547896896125⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk029_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 24 12 12 chunk029_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 12 12 24 chunk029_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 29 0 12 36 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
