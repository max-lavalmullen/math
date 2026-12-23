import MathProofs.SequentialBernFallSegA200B200Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA200B200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 16 0 12 = some ⟨-1547039643698656324625045683689608289,-736256796427592968683052467848422889⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 16 12 12 = some ⟨-8574672369651470839754142331564720738,-5402435671711885557314979201038782401⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 16 24 12 = some ⟨-17937649314932481549807651285600424852,-12145254916192456082093739905529039078⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk016_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 16 12 12 12 chunk016_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 16 0 12 24 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 17 0 12 = some ⟨-1800209480003138794931249409519032324,-901089263789857304383461848698525746⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 17 12 12 = some ⟨-10017626924210320403212879743451780204,-6453806504045721939686943500916376653⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 17 24 12 = some ⟨-20986324987643201963673322575999748349,-14429664243448163687001651551353393050⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk017_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 17 12 12 12 chunk017_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 72 36 17 0 12 24 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA200B200
