import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 0 12 = some ⟨-16473203188033904428761250842378569189,94033716327521509300192297522160248691⟩ := by decide +kernel
theorem chunk046_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 12 12 = some ⟨8887718167218919172728118748775694384,217603795455882710802555982824690986717⟩ := by decide +kernel
theorem chunk046_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 24 12 = some ⟨-34527573396853613646840752996574965084,73042194594363833285715932175579964303⟩ := by decide +kernel
theorem chunk046_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 36 12 = some ⟨-67390590071850020523585343079382426497,-22885120286710773595797079699708498974⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk046_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 24 12 12 chunk046_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 12 12 24 chunk046_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 46 0 12 36 chunk046_00 h01
  exact h00
theorem chunk047_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 0 12 = some ⟨-8683472567487770498543234672985735203,104433645221601725226626360349296139641⟩ := by decide +kernel
theorem chunk047_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 12 12 = some ⟨28930378772331437709072267802620000946,252679062028357370420914928799259576709⟩ := by decide +kernel
theorem chunk047_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 24 12 = some ⟨-15745405590871848507815876005865661831,101313825445661517357886275869958888136⟩ := by decide +kernel
theorem chunk047_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 36 12 = some ⟨-64727469760247221381605708612223839417,-19169897127120928426255176436861357931⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk047_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 24 12 12 chunk047_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 12 12 24 chunk047_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 47 0 12 36 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
