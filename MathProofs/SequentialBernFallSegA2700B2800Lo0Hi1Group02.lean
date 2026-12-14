import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 4 0 12 = some ⟨35394604575191563248448498547629380,201744889858528821357754964047561309⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 4 12 12 = some ⟨283942984506671749972371289166620623,1120737244610784445012786880272376231⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 4 24 12 = some ⟨633138356670591939314441482074467695,2373695216007316481448267442797545744⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk004_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 4 12 12 12 chunk004_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 4 0 12 24 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 5 0 12 = some ⟨73766590305562181148784080117269266,332016488177056757877165426136478601⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 5 12 12 = some ⟨570596375499172399032342493106291305,1851203458881379867650903143560151804⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 5 24 12 = some ⟨1259987691988338632792881979239802541,3901896851556293057536455296012407105⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk005_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 5 12 12 12 chunk005_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 5 0 12 24 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
