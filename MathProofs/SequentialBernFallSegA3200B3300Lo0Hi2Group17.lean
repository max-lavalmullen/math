import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 0 12 = some ⟨-6259243370374090366943619237835057995,5076363971640181756003027034498150907⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 12 12 = some ⟨-16726379364727983158765587990301571061,9524587880928520804861736371907637007⟩ := by decide +kernel
theorem chunk034_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 24 12 = some ⟨-7546260971737965862727790602008399388,9683113493041623607014413647223207157⟩ := by decide +kernel
theorem chunk034_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 36 12 = some ⟨5057321331909469008330128641072650687,13527599267636756763461891603352058749⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk034_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 24 12 12 chunk034_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 12 12 24 chunk034_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 34 0 12 36 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 0 12 = some ⟨-8112101614935277047354609318625792219,4200649653055623742384080291197331885⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 12 12 = some ⟨-22371161927923683771724525598720341523,5345762315000279166895450365273897359⟩ := by decide +kernel
theorem chunk035_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 24 12 = some ⟨-11952062850894800709516621941894424881,5816292990382557446564426475213897911⟩ := by decide +kernel
theorem chunk035_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 36 12 = some ⟨3621040678476799870926851902099442381,11719768034473409270631283102017368909⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk035_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 24 12 12 chunk035_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 12 12 24 chunk035_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 35 0 12 36 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
