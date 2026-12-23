import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 0 12 = some ⟨246538983962798668104485623101562231,1540725912190720158488774072563288609⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 12 12 = some ⟨1935155738013862123606723161417550248,6773088572328220893007248309970143765⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 24 12 = some ⟨2329664744801274958187387418632888618,10110835000748065021144541813869468910⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 36 12 = some ⟨1195995827184023559124672104289433642,8710457128415015563139279042171143744⟩ := by decide +kernel
theorem chunk016_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 48 12 = some ⟨437340008343130016929944348748291311,5339460215473432278067293626838073826⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk016_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 36 12 12 chunk016_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 24 12 24 chunk016_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 12 12 36 chunk016_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 16 0 12 48 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 0 12 = some ⟨141893914198681262671874890686795081,1689488859167042729780304982808177161⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 12 12 = some ⟨1479954803000429841426220720487493653,7212015094554499023659991513881582771⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 24 12 = some ⟨1313344133151498966731329931172054053,10193483600147244025884214025679234064⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 36 12 = some ⟨25703766358024597081274770537233507,8399972247782383643194958500708278801⟩ := by decide +kernel
theorem chunk017_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 48 12 = some ⟨-357100669403033362164365737122053173,4980520903092817462651886928597049300⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk017_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 36 12 12 chunk017_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 24 12 24 chunk017_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 12 12 36 chunk017_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 17 0 12 48 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
