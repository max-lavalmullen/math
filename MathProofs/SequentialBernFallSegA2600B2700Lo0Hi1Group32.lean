import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 0 12 = some ⟨-14540429301468102641810028514398609119,-3702860866342599098983796430520211418⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 12 12 = some ⟨-70934140978046842674855344710065168131,-29915931371671898415867487135887126814⟩ := by decide +kernel
theorem chunk064_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 24 12 = some ⟨-127819017844082753475935856649231587415,-66054932621154621824427016874521643244⟩ := by decide +kernel
theorem chunk064_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 36 12 = some ⟨-146727600984373388899363057112528455795,-84087017714400977404026781104325994537⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk064_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 24 12 12 chunk064_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 12 12 24 chunk064_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 64 0 12 36 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 0 12 = some ⟨-15071681685874373150292114615760366482,-4020983466571913898604654336075102625⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 12 12 = some ⟨-73924011751843139014401688940994151423,-31846154321441390018662318459636070469⟩ := by decide +kernel
theorem chunk065_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 24 12 = some ⟨-133177597780481852188935773657203425042,-69936029423097630840873657265284133946⟩ := by decide +kernel
theorem chunk065_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 36 12 = some ⟨-153666963383941064610939612973907068056,-89028626315136079171881218997177191434⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk065_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 24 12 12 chunk065_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 12 12 24 chunk065_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 65 0 12 36 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
