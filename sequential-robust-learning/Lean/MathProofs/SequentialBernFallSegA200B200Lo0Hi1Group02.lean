import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 4 0 12 = some ⟨-49873779344758651200553916661804950,-8549729834645016060448452902622477⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 4 12 12 = some ⟨-257268194511132125653961106169185820,-79859426259990498118758991464807919⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 4 24 12 = some ⟨-532425524355914717977287095185216889,-187261994028676100739761181353277182⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk004_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 4 12 12 12 chunk004_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 4 0 12 24 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 5 0 12 = some ⟨-82421195153113735088050562814637456,-18787371461765851077978850743633858⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 5 12 12 = some ⟨-432413933831654986438695618061806756,-163498315568471571180693537862843558⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 5 24 12 = some ⟨-900787066398755126973098056204739202,-376196358060128947873830048013331375⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk005_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 5 12 12 12 chunk005_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 5 0 12 24 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
