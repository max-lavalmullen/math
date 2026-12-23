import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 60 0 12 = some ⟨-24181953140013202597748424841079866499,-4619616800136245653395418627289758874⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 60 12 12 = some ⟨-99387745170157270820829162710061863282,-33908555585911468539303067951195680964⟩ := by decide +kernel
theorem chunk060_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 60 24 12 = some ⟨-136786185215237941609653834282214796425,-60105830094801208839345990851232013006⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk060_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 60 12 12 12 chunk060_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 60 0 12 24 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 61 0 12 = some ⟨-25088036568055731625308925169763124358,-4959554097801769309395753106679524642⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 61 12 12 = some ⟨-102986728495372309586703981550354693337,-35834641855116879058126713222674733178⟩ := by decide +kernel
theorem chunk061_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 61 24 12 = some ⟨-142240774350656039044886932284877972089,-63278421497491153416432770480416732935⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk061_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 61 12 12 12 chunk061_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 61 0 12 24 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
