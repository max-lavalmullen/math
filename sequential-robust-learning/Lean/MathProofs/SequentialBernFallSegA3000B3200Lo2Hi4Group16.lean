import MathProofs.SequentialBernFallSegA3000B3200Lo2Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 32 0 12 = some ⟨-55798776720903013381176384145903408,4160433854200699299840769717190155881⟩ := by decide +kernel
theorem chunk032_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 32 12 12 = some ⟨171520494028794364960811321835999268,646593420864620840422170309403811429⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk032_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 32 0 12 12 chunk032_00 h01
  exact h00
theorem chunk033_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 33 0 12 = some ⟨-674116069438372772994703805315064195,3408971511537729305302312660710758030⟩ := by decide +kernel
theorem chunk033_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 33 12 12 = some ⟨155989385468804807500797023053591616,601141887814539821289393826651234131⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h01 := chunk033_01
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 2 4 48 24 33 0 12 12 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA3000B3200Lo2Hi4
