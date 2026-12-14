import MathProofs.SequentialBernFallSegA2600B2700Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 20 0 12 = some ⟨10808624661948365915129284861598817036,19671956821152708977666126910521486606⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 20 12 12 = some ⟨8184151470194813163898208832886490963,15498395213010339446196513652446429522⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk020_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 20 0 12 12 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 21 0 12 = some ⟨12036192955748929377477348295871568615,21744280616728100112384313705995801369⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 21 12 12 = some ⟨8986988107556822357649922033676218527,16877002094851899990539666764723142463⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk021_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 112 24 21 0 12 12 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo1Hi2
