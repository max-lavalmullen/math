import MathProofs.SequentialRiskShortA300B450Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 0 8 = some ⟨0,44212400172587971151847150023710014069⟩ := by decide +kernel
theorem chunk008_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 8 8 = some ⟨80850037139911223354129628657774818,18437278354829103075131658992409979760⟩ := by decide +kernel
theorem chunk008_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 16 8 = some ⟨1561997408038126454291596525953340,110943233562394304912088817706104983⟩ := by decide +kernel
theorem chunk008_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 24 8 = some ⟨107623495474996189465672622509,22164198469935095148391986065599⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk008_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 16 8 8 chunk008_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 8 8 16 chunk008_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 8 0 8 24 chunk008_00 h01
  exact h00
theorem chunk009_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 0 8 = some ⟨0,40406167685057828214820020493608847848⟩ := by decide +kernel
theorem chunk009_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 8 8 = some ⟨39828616797851531796933699046326629,18470818897773742908024420728215568266⟩ := by decide +kernel
theorem chunk009_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 16 8 = some ⟨1169236247341543204351407222712775,100568294210990160981717601620192101⟩ := by decide +kernel
theorem chunk009_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 24 8 = some ⟨63736799244784487025415718443,18176734192330198336834439944703⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h03 := chunk009_03
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 16 8 8 chunk009_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 8 8 16 chunk009_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 12 32 9 0 8 24 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA300B450
