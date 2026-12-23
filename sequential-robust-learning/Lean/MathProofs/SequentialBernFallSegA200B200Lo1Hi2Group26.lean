import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 0 12 = some ⟨-187242334566673918036363725703134719634,-152200460661621372211147043900715772865⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 12 12 = some ⟨-199231373652605966209932247188357044112,-163588576920955338281489818359450941952⟩ := by decide +kernel
theorem chunk052_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 24 12 = some ⟨-184411032581906030950251260546016370941,-152713621279083668804614616532610122367⟩ := by decide +kernel
theorem chunk052_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 36 12 = some ⟨-151040790981179393534514506863669390310,-125530642135853467584499720070351655160⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk052_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 24 12 12 chunk052_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 12 12 24 chunk052_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 52 0 12 36 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 0 12 = some ⟨-194211957227837057237689626065935564305,-156754600394720158815322356870845076786⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 12 12 = some ⟨-206657842532321614062281632574460616198,-169113429487666195439434011783824366061⟩ := by decide +kernel
theorem chunk053_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 24 12 = some ⟨-191501576881892988319390738956308102706,-157884102749349221651922091269148146608⟩ := by decide +kernel
theorem chunk053_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 36 12 = some ⟨-156600168725510100321831020446410259741,-129937387316397333389161503101966733753⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk053_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 24 12 12 chunk053_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 12 12 24 chunk053_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 53 0 12 36 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
