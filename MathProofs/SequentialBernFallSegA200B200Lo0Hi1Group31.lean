import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 62 0 12 = some ⟨-11843956390337475737744924940194230033,-2456482411868442527749540323410460668⟩ := by decide +kernel
theorem chunk062_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 62 12 12 = some ⟨-72462291385126459208727565689105591122,-35044952553058526576681627478929876304⟩ := by decide +kernel
theorem chunk062_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 62 24 12 = some ⟨-192711849850928877044485118509290019463,-118875742028046189638440197075023731058⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk062_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 62 12 12 12 chunk062_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 62 0 12 24 chunk062_00 h01
  exact h00
theorem chunk063_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 63 0 12 = some ⟨-11124477293927269877411120767783207788,-1453827011696309339382901620646522402⟩ := by decide +kernel
theorem chunk063_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 63 12 12 = some ⟨-67644099203649212469536024666033994774,-30471702366084174283733223766593867030⟩ := by decide +kernel
theorem chunk063_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 63 24 12 = some ⟨-185455963073076229752319696647038352375,-112798895442763833849252851404018232541⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk063_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 63 12 12 12 chunk063_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 63 0 12 24 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
