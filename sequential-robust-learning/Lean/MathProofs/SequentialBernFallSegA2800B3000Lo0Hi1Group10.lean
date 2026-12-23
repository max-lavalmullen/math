import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 20 0 12 = some ⟨1451464012031614480383017059501871686,3375395880468892458543824597250525186⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 20 12 12 = some ⟨9556500780709077367064260147872593687,17755216007961937202885555193155176443⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 20 24 12 = some ⟨18164612110623015508112798040578051123,33264846454492484148099336237143679220⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk020_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 20 12 12 12 chunk020_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 20 0 12 24 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 21 0 12 = some ⟨1634506473912617057561135389530068831,3668328222188757689914932234248216229⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 21 12 12 = some ⟨10431483962522013697874288020364024563,19334046295619913837431403706721936598⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 21 24 12 = some ⟨19538390238925804736631079189000510534,35757345035534468458099180072949425847⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk021_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 21 12 12 12 chunk021_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 21 0 12 24 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
