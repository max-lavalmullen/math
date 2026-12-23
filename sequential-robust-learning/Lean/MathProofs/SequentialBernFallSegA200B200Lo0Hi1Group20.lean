import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 40 0 12 = some ⟨-12844473692494067528250795309833412626,-6906194675262026664817981755664378033⟩ := by decide +kernel
theorem chunk040_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 40 12 12 = some ⟨-71752791217063679231905150515228895529,-49688413239363245485682831228303877124⟩ := by decide +kernel
theorem chunk040_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 40 24 12 = some ⟨-151297773534627980347831590701556057929,-112299754436958407836502483692402746732⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk040_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 40 12 12 12 chunk040_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 40 0 12 24 chunk040_00 h01
  exact h00
theorem chunk041_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 41 0 12 = some ⟨-13329673422953689713552174601051165278,-7097829411837631118675343427305841204⟩ := by decide +kernel
theorem chunk041_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 41 12 12 = some ⟨-74817139515641966752773079318542939779,-51622777957400808478010321307383579984⟩ := by decide +kernel
theorem chunk041_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 41 24 12 = some ⟨-158068489151012199231376400892735973683,-116745979657659592711406919163043631934⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk041_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 41 12 12 12 chunk041_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 41 0 12 24 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
