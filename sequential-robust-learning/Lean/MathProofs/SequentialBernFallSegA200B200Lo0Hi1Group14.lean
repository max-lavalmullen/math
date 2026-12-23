import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 28 0 12 = some ⟨-6337042428437584334254341160002868257,-3445507901641954964828710551582871411⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 28 12 12 = some ⟨-35168505429995702620485488356401323694,-24242835109433677795779030126552753376⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 28 24 12 = some ⟨-72960477201559093056945714164032589291,-53677722246607570087884583116116493767⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk028_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 28 12 12 12 chunk028_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 28 0 12 24 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 29 0 12 = some ⟨-6793750459911356086727357462689201751,-3722384146847939302189962679514088336⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 29 12 12 = some ⟨-37973339163865927472106640361310084242,-26321859893324312353689647787187485485⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 29 24 12 = some ⟨-78984846881123280016054574181940122030,-58353429347333441402052503776208204015⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk029_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 29 12 12 12 chunk029_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 29 0 12 24 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
