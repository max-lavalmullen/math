import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 0 12 = some ⟨-72127345828748481576470580005596806764,24183351100021409754174719721919712011⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 12 12 = some ⟨-192720857147489719007256838568568298509,9436745501890788043381963931400031585⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 24 12 = some ⟨-165204599729427540962186750593288446579,-44793181336745962610654707106018882358⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 36 12 = some ⟨-79774288005345141498174686185302601920,-35849357592684882014813338892773529502⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk030_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 24 12 12 chunk030_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 12 12 24 chunk030_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 30 0 12 36 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 0 12 = some ⟨-65456386344415447666028744964756417694,37723221544056825122965862777587574217⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 12 12 = some ⟨-166201836869994375840241046248799159196,43789097872819570564326682505796185521⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 24 12 = some ⟨-154178754193549562278540339515858115411,-33969867523920352054375101588024897870⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 36 12 = some ⟨-82649515196386076097011375906859820726,-35807151197267006537282781254277039745⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk031_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 24 12 12 chunk031_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 12 12 24 chunk031_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 31 0 12 36 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
