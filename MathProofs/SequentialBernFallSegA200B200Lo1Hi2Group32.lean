import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk064_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 0 12 = some ⟨-260850030094216884067676833809246979996,-209121304395482100185335405273403333127⟩ := by decide +kernel
theorem chunk064_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 12 12 = some ⟨-284094396897242444287137069529846028406,-231894083864167102178068756329582523784⟩ := by decide +kernel
theorem chunk064_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 24 12 = some ⟨-266465153588510139449419554346148999411,-220771671410005431847821884321449273814⟩ := by decide +kernel
theorem chunk064_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 36 12 = some ⟨-219166492603911322084123159395302433225,-182843383147071240353339742136438403637⟩ := by decide +kernel

theorem row064 : row 64 = some (R 64) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk064_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 24 12 12 chunk064_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 12 12 24 chunk064_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 64 0 12 36 chunk064_00 h01
  exact h00
theorem chunk065_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 0 12 = some ⟨-266686301686122874631660935038634020880,-212865952202035650713390749567114747777⟩ := by decide +kernel
theorem chunk065_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 12 12 = some ⟨-290923068652635030541664947173358546568,-236792952905770329274933817532852528351⟩ := by decide +kernel
theorem chunk065_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 24 12 = some ⟨-274108850160960027904377085595758552588,-225561866868594039223748886118732630372⟩ := by decide +kernel
theorem chunk065_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 36 12 = some ⟨-225292013301614973109821033097137410080,-187433397361513673266655337901624556525⟩ := by decide +kernel

theorem row065 : row 65 = some (R 65) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk065_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 24 12 12 chunk065_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 12 12 24 chunk065_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 65 0 12 36 chunk065_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
