import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 68 0 12 = some ⟨-5922676123618607938596104385260977744,3888582946404560735293435828039270583⟩ := by decide +kernel
theorem chunk068_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 68 12 12 = some ⟨-40325937282638037658343788486155507742,-3095319076810824208718940967267007980⟩ := by decide +kernel
theorem chunk068_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 68 24 12 = some ⟨-143589429811654979246307534335861000398,-66649177592626665085884251450029952523⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk068_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 68 12 12 12 chunk068_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 68 0 12 24 chunk068_00 h01
  exact h00
theorem chunk069_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 69 0 12 = some ⟨-5098761854081710602113968451888177965,5316314005734063468083012315294236201⟩ := by decide +kernel
theorem chunk069_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 69 12 12 = some ⟨-33906021293431652716414658259367422690,3705013474810719870118167090787049208⟩ := by decide +kernel
theorem chunk069_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 69 24 12 = some ⟨-132998742269405906815449101295215666386,-56087756590806336421266304276803388818⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk069_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 69 12 12 12 chunk069_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 69 0 12 24 chunk069_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
