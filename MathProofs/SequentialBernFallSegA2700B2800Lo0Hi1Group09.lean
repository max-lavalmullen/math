import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 18 0 12 = some ⟨2336747523115021338144565314172382140,5174244525414396275772173008210280022⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 18 12 12 = some ⟨14337706197091367051591118633748753635,26581504833813831522978368974384382505⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 18 24 12 = some ⟨25541552316767260960394684468011090525,46681458438280764888366902989725375277⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk018_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 18 12 12 12 chunk018_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 18 0 12 24 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 19 0 12 = some ⟨2539566955517211939545109221449233598,5503757630876035748768598396560241634⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 19 12 12 = some ⟨15187212750818778931705979438192060888,28120417721533330822543346209817676572⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 19 24 12 = some ⟨26433758835920463556163604271483816768,48605564642515752299519317918550049702⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk019_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 19 12 12 12 chunk019_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 19 0 12 24 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
