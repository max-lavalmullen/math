import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 0 12 = some ⟨-32688838505620759928404240177788826330,-7520750854811498453075639384858234070⟩ := by decide +kernel
theorem chunk056_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 12 12 = some ⟨-117021354574287019623747240101131524378,-45277869529039146817089984188349700567⟩ := by decide +kernel
theorem chunk056_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 24 12 = some ⟨-137294810874767633782036128354102625451,-64353850236362753304058260182404754556⟩ := by decide +kernel
theorem chunk056_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 36 12 = some ⟨-91493968025656220025910519524308636717,-44201889630094745470317793068418766538⟩ := by decide +kernel
theorem chunk056_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 48 12 = some ⟨-36157119905356537557050900633621332138,-15937843810336780499060961423502946511⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk056_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 36 12 12 chunk056_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 24 12 24 chunk056_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 12 12 36 chunk056_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 56 0 12 48 chunk056_00 h01
  exact h00
theorem chunk057_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 0 12 = some ⟨-32858486289004462869996556649747803602,-7714938670743432726940332641709666346⟩ := by decide +kernel
theorem chunk057_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 12 12 = some ⟨-118459049248708778522461484504953389576,-46287661766684213586559756197812587935⟩ := by decide +kernel
theorem chunk057_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 24 12 = some ⟨-140868760564545134965777484319614416796,-66168572213082695140958913972964069903⟩ := by decide +kernel
theorem chunk057_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 36 12 = some ⟨-95647465464661237977009695983114078370,-46214931020639596477610168871422386203⟩ := by decide +kernel
theorem chunk057_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 48 12 = some ⟨-38726461706903761470985831114900093142,-17205592418205118533554703110810896591⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk057_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 36 12 12 chunk057_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 24 12 24 chunk057_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 12 12 36 chunk057_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 57 0 12 48 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
