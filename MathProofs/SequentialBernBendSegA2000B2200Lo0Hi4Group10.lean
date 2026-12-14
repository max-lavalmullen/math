import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 0 12 = some ⟨-102824650924993786880990855229942372780,-4835486432292307605494444759952040093⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 12 12 = some ⟨-273775970074864449288076145675413352375,-41806805696449519033880427813692112558⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 24 12 = some ⟨-149211869538591834962580173340020754848,-35994719959114923300644819663404291796⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 36 12 = some ⟨-34599954267483390221555869199695940702,-6198560063767952203340097360665469499⟩ := by decide +kernel
theorem chunk020_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 48 12 = some ⟨-2376095295408861977327046597274292660,1638849133250856659375901889554383855⟩ := by decide +kernel
theorem chunk020_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 60 12 = some ⟨97343418715942388587983629364612815,943383026161016197257284003525921378⟩ := by decide +kernel
theorem chunk020_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 72 12 = some ⟨22751177953815019683403720912265126,154112253116514781707454998102493343⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk020_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 60 12 12 chunk020_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 48 12 24 chunk020_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 36 12 36 chunk020_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 24 12 48 chunk020_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 12 12 60 chunk020_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 20 0 12 72 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 0 12 = some ⟨-119340096142156918417593213444442401451,-7086282523432924704299225605552746747⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 12 12 = some ⟨-310103661332744561471304170490467207146,-49833230520117352623610418639803068154⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 24 12 = some ⟨-162912013097465000805600094648347455704,-42742335438088306750618880587706853534⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 36 12 = some ⟨-37176851374060104227634849617886908509,-7700242371336162181076607012101067467⟩ := by decide +kernel
theorem chunk021_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 48 12 = some ⟨-2629094954538263777117816367922488068,1319873215418968035010813361268502083⟩ := by decide +kernel
theorem chunk021_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 60 12 = some ⟨90869555916576182578037238143532954,902797706490955230200427089051192538⟩ := by decide +kernel
theorem chunk021_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 72 12 = some ⟨21219299689881468624802709509467973,146066046828658861812397351128748584⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk021_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 60 12 12 chunk021_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 48 12 24 chunk021_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 36 12 36 chunk021_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 24 12 48 chunk021_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 12 12 60 chunk021_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 21 0 12 72 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
