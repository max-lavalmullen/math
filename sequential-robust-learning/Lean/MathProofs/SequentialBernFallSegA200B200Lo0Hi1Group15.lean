import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 30 0 12 = some ⟨-7402879417499467518946667622429246555,-4021329373688682204096039814976377485⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 30 12 12 = some ⟨-40996635925213199679699290765421442114,-28490449470881240187664815181934800969⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 30 24 12 = some ⟨-85433422629322015023097969683255802089,-63105569607467251566406411793494178353⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk030_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 30 12 12 12 chunk030_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 30 0 12 24 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 31 0 12 = some ⟨-7856743833947350232603136770443956731,-4357357977482754341528178485427154370⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 31 12 12 = some ⟨-44020365102201637829505139723175813774,-30685349234662001734775535989083195605⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 31 24 12 = some ⟨-91932431819539685577859176779990980531,-68163127110981972767484880020835692442⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk031_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 31 12 12 12 chunk031_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 31 0 12 24 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
