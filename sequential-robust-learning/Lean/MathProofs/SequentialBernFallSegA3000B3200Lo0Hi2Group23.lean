import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 0 12 = some ⟨-22116890142120950028562198830933813961,-2784537790695860888703448370711506521⟩ := by decide +kernel
theorem chunk046_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 12 12 = some ⟨-78689702670761939833421417287087671729,-23264766297746525419082525801348748676⟩ := by decide +kernel
theorem chunk046_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 24 12 = some ⟨-84697400316215585977277906405843286179,-33699203087941094946209439902746593947⟩ := by decide +kernel
theorem chunk046_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 36 12 = some ⟨-46787686079906278885738358336484511862,-18784160164703215807163639250311129595⟩ := by decide +kernel
theorem chunk046_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 48 12 = some ⟨-12470517586762656620691850205396367257,-1876859012144856959406738550588784990⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk046_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 36 12 12 chunk046_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 24 12 24 chunk046_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 12 12 36 chunk046_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 46 0 12 48 chunk046_00 h01
  exact h00
theorem chunk047_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 0 12 = some ⟨-23730785638990260907776578301392894134,-3392083276120816966665614876790914422⟩ := by decide +kernel
theorem chunk047_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 12 12 = some ⟨-84111687527686770434060019258886087104,-26290898473203995363821738435588794490⟩ := by decide +kernel
theorem chunk047_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 24 12 = some ⟨-91025859651055295135053994773795472872,-37642466973259843599031117233018704842⟩ := by decide +kernel
theorem chunk047_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 36 12 = some ⟨-51401900539274476962114828335154665295,-21681643724758988639450892264216921610⟩ := by decide +kernel
theorem chunk047_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 48 12 = some ⟨-14684894795013867907923232887665395983,-3408360840813288876350290671809431580⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk047_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 36 12 12 chunk047_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 24 12 24 chunk047_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 12 12 36 chunk047_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 47 0 12 48 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
