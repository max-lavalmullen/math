import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 10 0 12 = some ⟨238696443240539430667451843524131681,702863635923245382230564802807749408⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 10 12 12 = some ⟨1731812161865730694417439516362898174,3833663771346091733762796631922524002⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 10 24 12 = some ⟨3680336823497181977629740448206091205,7989157246646285033496318840864772822⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk010_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 10 12 12 12 chunk010_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 10 0 12 24 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 11 0 12 = some ⟨318809348238025610637477990858225373,886255345032098933669431811998036852⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 11 12 12 = some ⟨2263612714677016912231295210752602848,4833552559019181611366671146043343740⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 11 24 12 = some ⟨4745921334508796678830812137793176547,10006192092391691398070034661852106135⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk011_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 11 12 12 12 chunk011_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 11 0 12 24 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
