import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk074_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 0 12 = some ⟨-299615725316957691232931309857251784581,-233922603377127047563225363950875068339⟩ := by decide +kernel
theorem chunk074_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 12 12 = some ⟨-341273388479668182278512918548426018197,-273953769816373467983907331218074238694⟩ := by decide +kernel
theorem chunk074_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 24 12 = some ⟨-329217669965066227357497447291816962192,-269890447461738309684988946420880900975⟩ := by decide +kernel
theorem chunk074_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 36 12 = some ⟨-274344899083839025543384249956870063715,-228116725629866821404120457240889345195⟩ := by decide +kernel

theorem row074 : row 74 = some (R 74) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk074_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 24 12 12 chunk074_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 12 12 24 chunk074_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 74 0 12 36 chunk074_00 h01
  exact h00
theorem chunk075_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 0 12 = some ⟨-302576030105965620968606988704558331719,-235187515444295367537129816340410977895⟩ := by decide +kernel
theorem chunk075_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 12 12 = some ⟨-346492904929674197430605907752080370159,-276928664666463555334676172620698484591⟩ := by decide +kernel
theorem chunk075_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 24 12 = some ⟨-335755230824521609318477319291907433999,-274088707715740517972652701258314947663⟩ := by decide +kernel
theorem chunk075_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 36 12 = some ⟨-279977336060503982519925461971968071905,-232340386149538516312119497444038950416⟩ := by decide +kernel

theorem row075 : row 75 = some (R 75) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk075_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 24 12 12 chunk075_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 12 12 24 chunk075_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 75 0 12 36 chunk075_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
