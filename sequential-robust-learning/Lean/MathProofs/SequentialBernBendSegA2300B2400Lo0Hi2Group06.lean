import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 0 12 = some ⟨-4405738653430215248860642645826867478,4990416317713687453812202571767614651⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 12 12 = some ⟨-17922242194085009107680759138235508649,12672779492980725146799230728815798039⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 24 12 = some ⟨-24982394926132071840105940276853535941,8930748778482339535665921109620390775⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 36 12 = some ⟨-13973393456928318608640597375813421504,3922930342361124140173656833656425050⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk012_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 24 12 12 chunk012_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 12 12 24 chunk012_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 12 0 12 36 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 0 12 = some ⟨-7309023673394892750829442661547630322,4821609822498466114856612296872011497⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 12 12 = some ⟨-29262201007841956750149451800729182328,9278421746032503316782018656229091560⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 24 12 = some ⟨-35990163143667902520816135381157184719,3487603824733039253456494250017060335⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 36 12 = some ⟨-18493452014103210300738088403154537318,1133008154643300544195644367726609122⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk013_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 24 12 12 chunk013_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 12 12 24 chunk013_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 13 0 12 36 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
