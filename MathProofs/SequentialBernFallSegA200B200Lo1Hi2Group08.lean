import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 0 12 = some ⟨-10519325745849999472842343096727410773,-7491742253151063069636980686505451197⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 12 12 = some ⟨-11343916769815577801382741784829642445,-8129618377800331798718992337923842537⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 24 12 = some ⟨-10772671397737930385152954986598428538,-7796644750587433312054818769891092040⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 36 12 = some ⟨-9158586222363593599156701441364915800,-6602413331848877543665450002952080611⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk016_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 24 12 12 chunk016_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 12 12 24 chunk016_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 16 0 12 36 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 0 12 = some ⟨-12359569449575128970491909528360442297,-8885792639814819300921240386126351142⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 12 12 = some ⟨-13331413984071320912282262743127219396,-9662364978365350963633058946672322927⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 24 12 = some ⟨-12660909621136291013935408515040505868,-9218876776606316733457808027678691171⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 36 12 = some ⟨-10747388343605850165842939714449914114,-7826617147822809265778347027505166747⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk017_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 24 12 12 chunk017_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 12 12 24 chunk017_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 17 0 12 36 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
