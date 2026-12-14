import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 44 0 12 = some ⟨-5858645695426629761626988970590234613,3061350992894424177988091544609128554⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 44 12 12 = some ⟨-22974160198420624864663417369359669790,8060390712975659875421328552974957125⟩ := by decide +kernel
theorem chunk044_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 44 24 12 = some ⟨-32355975522803933847963031270445753512,6698898037406663962547133477514504832⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk044_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 44 12 12 12 chunk044_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 44 0 12 24 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 45 0 12 = some ⟨-6840548998822330190613531736033942309,2600833232139254424216804046189717368⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 45 12 12 = some ⟨-27555336351651346250620786975560860704,5161338997968079260249389859196337624⟩ := by decide +kernel
theorem chunk045_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 45 24 12 = some ⟨-38632435602552738917852024684211702787,1898943765115823857365849170879507071⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk045_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 45 12 12 12 chunk045_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 45 0 12 24 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
