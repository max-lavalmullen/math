import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 0 12 = some ⟨-96483984338604671211333883718783385408,-77535349548551502778541602366641255785⟩ := by decide +kernel
theorem chunk038_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 12 12 = some ⟨-102205605226831637848414247999168812067,-82956197083559296134638324000541352084⟩ := by decide +kernel
theorem chunk038_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 24 12 = some ⟨-94751511703720643329642535379377148561,-77300907599709870449211081462797384390⟩ := by decide +kernel
theorem chunk038_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 36 12 = some ⟨-78323016130747933158787935129773061961,-63960063842081614612704385449141515213⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk038_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 24 12 12 chunk038_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 12 12 24 chunk038_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 38 0 12 36 chunk038_00 h01
  exact h00
theorem chunk039_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 0 12 = some ⟨-102562875858890867654018640374343125799,-82525855379975537291814765832230139705⟩ := by decide +kernel
theorem chunk039_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 12 12 = some ⟨-108718755657412586400120387473938662963,-88036488602114652567117176940950152092⟩ := by decide +kernel
theorem chunk039_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 24 12 = some ⟨-100566168055421141160480690213032741141,-82112155267030908639049282889413340229⟩ := by decide +kernel
theorem chunk039_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 36 12 = some ⟨-83036595666884179527504589462427721277,-67940142974151728106311447472083935613⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk039_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 24 12 12 chunk039_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 12 12 24 chunk039_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 39 0 12 36 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
