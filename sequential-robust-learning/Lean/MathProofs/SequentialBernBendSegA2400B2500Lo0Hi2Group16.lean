import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 0 12 = some ⟨-66055293328507498445897235505348821010,-10256135719685246446469986256580549150⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 12 12 = some ⟨-194068231689409066133043252488591018297,-54253553423961519847679723970338200733⟩ := by decide +kernel
theorem chunk032_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 24 12 = some ⟨-142453323812403762949643849111143935173,-59885651796503218939554047175085528627⟩ := by decide +kernel
theorem chunk032_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 36 12 = some ⟨-52940438316872315712209956904678422407,-27407630637368396610654508621904433914⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk032_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 24 12 12 chunk032_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 12 12 24 chunk032_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 32 0 12 36 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 0 12 = some ⟨-67958124714008957701451866305592003139,-9451631586909879629321896605600325139⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 12 12 = some ⟨-196618442875173815070413336616682416203,-52061782884557349852073489882352828131⟩ := by decide +kernel
theorem chunk033_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 24 12 = some ⟨-144928983328820171108587763302148479326,-59808449194230525120789648072066880125⟩ := by decide +kernel
theorem chunk033_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 36 12 = some ⟨-54979231638887539339422203753387712442,-28838517914002511826358783351954010254⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk033_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 24 12 12 chunk033_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 12 12 24 chunk033_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 33 0 12 36 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
