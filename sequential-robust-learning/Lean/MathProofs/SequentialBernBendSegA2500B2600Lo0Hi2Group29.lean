import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 0 12 = some ⟨-30108498627764122652113107889544948544,14527804518944549814262340823600795413⟩ := by decide +kernel
theorem chunk058_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 12 12 = some ⟨-92135127801596677995905538736219130981,25771757172387422523036729975881965893⟩ := by decide +kernel
theorem chunk058_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 24 12 = some ⟨-102228313247886144671857864912497373598,-10307821944318958752119449849063363185⟩ := by decide +kernel
theorem chunk058_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 36 12 = some ⟨-88543544067348218255646651970616536802,-38441291999814296241987243508737460334⟩ := by decide +kernel
theorem chunk058_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 48 12 = some ⟨-50573964879395736346366665380664042757,-30278077620872131986503245215515759271⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk058_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 36 12 12 chunk058_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 24 12 24 chunk058_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 12 12 36 chunk058_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 58 0 12 48 chunk058_00 h01
  exact h00
theorem chunk059_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 0 12 = some ⟨-28406670394551022593693317436403701600,18277398301303330081329109843988229803⟩ := by decide +kernel
theorem chunk059_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 12 12 = some ⟨-82141384241571166468344342408348892311,39357133493862273060149877842086269037⟩ := by decide +kernel
theorem chunk059_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 24 12 = some ⟨-91532970155664681204516439943694208538,911053474620788571010106586284698880⟩ := by decide +kernel
theorem chunk059_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 36 12 = some ⟨-85412849451695560664782452857738740614,-35024957711343030476557618342401179723⟩ := by decide +kernel
theorem chunk059_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 48 12 = some ⟨-51182382257477165803239181674176319360,-30121600960048348983365414639638625569⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk059_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 36 12 12 chunk059_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 24 12 24 chunk059_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 12 12 36 chunk059_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 59 0 12 48 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
