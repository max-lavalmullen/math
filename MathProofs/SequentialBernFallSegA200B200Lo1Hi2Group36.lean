import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk072_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 0 12 = some ⟨-295080068188540618648018108196502641259,-231907797456185012840526759447986268600⟩ := by decide +kernel
theorem chunk072_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 12 12 = some ⟨-332915497708860687282597238344796165548,-267542427264928808339939013904465468324⟩ := by decide +kernel
theorem chunk072_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 24 12 = some ⟨-318433202200972294011485156862649996713,-260945411736223887522584452419676105223⟩ := by decide +kernel
theorem chunk072_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 36 12 = some ⟨-264490409563808334161067207062798062485,-219849841930007625973581046190141269511⟩ := by decide +kernel

theorem row072 : row 72 = some (R 72) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk072_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 24 12 12 chunk072_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 12 12 24 chunk072_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 72 0 12 36 chunk072_00 h01
  exact h00
theorem chunk073_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 0 12 = some ⟨-297900492520413448328724722531044525498,-233109939778912659888423240127421713713⟩ := by decide +kernel
theorem chunk073_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 12 12 = some ⟨-337260381431325250439414112269778089834,-270680521797137108836722229775569911226⟩ := by decide +kernel
theorem chunk073_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 24 12 = some ⟨-323735202053935875525670596376151299747,-265630117031673477150060480250329423643⟩ := by decide +kernel
theorem chunk073_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 36 12 = some ⟨-269336964040253496225876195060159517477,-224172023631787785443979995786471289411⟩ := by decide +kernel

theorem row073 : row 73 = some (R 73) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk073_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 24 12 12 chunk073_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 12 12 24 chunk073_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 73 0 12 36 chunk073_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
