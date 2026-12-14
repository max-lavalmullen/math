import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 0 12 = some ⟨-16516998775604570180456746693224575274,-1747916561538365799866066855900658028⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 12 12 = some ⟨-69892382550699961709265976646136975670,-20227120580156340762284488887930242245⟩ := by decide +kernel
theorem chunk034_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 24 12 = some ⟨-88633883104134686694070997482558567723,-35627899569552923598449423284291703879⟩ := by decide +kernel
theorem chunk034_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 36 12 = some ⟨-58838883008382407004439820582476642388,-27212378018033715038910570005759755770⟩ := by decide +kernel
theorem chunk034_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 48 12 = some ⟨-24569625268698027527290707314208502431,-10523581751748169119278546523146392975⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk034_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 36 12 12 chunk034_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 24 12 24 chunk034_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 12 12 36 chunk034_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 34 0 12 48 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 0 12 = some ⟨-18395175711614784172071579045209237340,-2345555852240027773134359696740699823⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 12 12 = some ⟨-77278937698201449552289334681909766006,-23344370868201518361721882756184752004⟩ := by decide +kernel
theorem chunk035_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 24 12 = some ⟨-96102819341189474824709644785044771921,-39579633554696063715071473981010038603⟩ := by decide +kernel
theorem chunk035_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 36 12 = some ⟨-62389082705050423190880512858476186150,-29918765506338398080802996934792216948⟩ := by decide +kernel
theorem chunk035_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 48 12 = some ⟨-25886859702097757966217049711505026602,-11539480868013675243380019447571600679⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk035_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 36 12 12 chunk035_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 24 12 24 chunk035_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 12 12 36 chunk035_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 35 0 12 48 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
