import MathProofs.SequentialRiskShortA300B450Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 0 8 = some ⟨14126475394215611491617623768889146,8566064366640404028008681203369203032⟩ := by decide +kernel
theorem chunk002_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 8 8 = some ⟨27247083868447925147047515145055506,4282691063193362861551200508317883179⟩ := by decide +kernel
theorem chunk002_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 16 8 = some ⟨483769457205914644770184931027495,59861969940622679396057387928887532⟩ := by decide +kernel
theorem chunk002_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 24 8 = some ⟨191321945213443385341017762111,31052039253256150523443727527561⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk002_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 16 8 8 chunk002_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 8 8 16 chunk002_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 2 0 8 24 chunk002_00 h01
  exact h00
theorem chunk003_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 0 8 = some ⟨98716469654267151186864900569387074,15973083706695426960306959069658779405⟩ := by decide +kernel
theorem chunk003_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 8 8 = some ⟨108016527756794282530047978895710521,7548365142166419048059375819201584926⟩ := by decide +kernel
theorem chunk003_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 16 8 = some ⟨1485964577518106826394591676660221,90745304019248566752204929512929933⟩ := by decide +kernel
theorem chunk003_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 24 8 = some ⟨427464376440373764268740219696,36649270008785072807420198597320⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk003_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 16 8 8 chunk003_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 8 8 16 chunk003_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 3 0 8 24 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA300B450
