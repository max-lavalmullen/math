import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 0 12 = some ⟨-5832631590534298137423353013872140027,420909805946199493176905674808456786⟩ := by decide +kernel
theorem chunk052_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 12 12 = some ⟨-27048355413331315623651634313829702694,-3447191309595314861316966118775402244⟩ := by decide +kernel
theorem chunk052_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 24 12 = some ⟨-50361814216197300769807905224518221336,-12732613624995822684566449033621693026⟩ := by decide +kernel
theorem chunk052_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 36 12 = some ⟨-56870839012188224149182053442110712521,-18441324154597398015803606305847962958⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk052_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 24 12 12 chunk052_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 12 12 24 chunk052_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 52 0 12 36 chunk052_00 h01
  exact h00
theorem chunk053_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 0 12 = some ⟨-6594402861546893485091693701709818532,107541395162747620202687233707346813⟩ := by decide +kernel
theorem chunk053_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 12 12 = some ⟨-30867243580686319422060701720285732340,-5461628630461327591943867629520267473⟩ := by decide +kernel
theorem chunk053_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 24 12 = some ⟨-57061308611455535987243956490925973424,-17131156147088336985731455256777987605⟩ := by decide +kernel
theorem chunk053_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 36 12 = some ⟨-64416769317039046840364809303598189650,-23833518735899786428438673442256299528⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk053_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 24 12 12 chunk053_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 12 12 24 chunk053_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 53 0 12 36 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
