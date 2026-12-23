import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 0 12 = some ⟨-25172245193881741116216214146335687027,-4011811113184527596738259000346793418⟩ := by decide +kernel
theorem chunk048_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 12 12 = some ⟨-89282060137832134971674747481645293392,-29273478974422670810531859737896063073⟩ := by decide +kernel
theorem chunk048_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 24 12 = some ⟨-97203445254118609947969996688034831401,-41553177577704056732317207297184762373⟩ := by decide +kernel
theorem chunk048_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 36 12 = some ⟨-55984364659712127566139309228787142057,-24578934440205275251122684811165501584⟩ := by decide +kernel
theorem chunk048_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 48 12 = some ⟨-16952502016166925784206037357051070890,-4924280771158241735337792680653252363⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk048_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 36 12 12 chunk048_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 24 12 24 chunk048_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 12 12 36 chunk048_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 0 12 48 chunk048_00 h01
  exact h00
theorem chunk049_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 0 12 = some ⟨-26406414166196684169334472869060146621,-4579326084532593512346476727794054437⟩ := by decide +kernel
theorem chunk049_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 12 12 = some ⟨-94086728612368142599256586591758763674,-31981270292226781699335982222706204454⟩ := by decide +kernel
theorem chunk049_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 24 12 = some ⟨-103116667809929309269134762657072508372,-45125108547506313448453086370289083114⟩ := by decide +kernel
theorem chunk049_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 36 12 = some ⟨-60541067339499777644905673348877361919,-27276336749502290122045551850515634222⟩ := by decide +kernel
theorem chunk049_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 48 12 = some ⟨-19259904265615269420769221021978773527,-6355167717300003345194383997841983017⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk049_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 36 12 12 chunk049_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 24 12 24 chunk049_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 12 12 36 chunk049_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 0 12 48 chunk049_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
