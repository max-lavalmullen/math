import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 0 12 = some ⟨31991015389603369369578471806499979,349156897567179031728915320828699019⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 12 12 = some ⟨173060602634439336487617855029073800,1463674048512843899118203742146585203⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 24 12 = some ⟨187132558634418332213728402473099723,1704182965105279524147353582931646112⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 36 12 = some ⟨92091704453595726030288151658983960,936158512979148758077126130571477743⟩ := by decide +kernel
theorem chunk002_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 48 12 = some ⟨23584734525311297332823250585213513,284001651336420550734350214231348403⟩ := by decide +kernel
theorem chunk002_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 60 12 = some ⟨3588185457422557778212746007057018,49736155609870662243276068355599880⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk002_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 48 12 12 chunk002_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 36 12 24 chunk002_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 24 12 36 chunk002_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 12 12 48 chunk002_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 2 0 12 60 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 0 12 = some ⟨127877619313754629800155358514794965,774030320865451448371724739714909213⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 12 12 = some ⟨625316059403721155407732593400507430,3216330479676854081851242726565593196⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 24 12 = some ⟨657627660875888957727444200930548371,3664649636570451785396435209878536222⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 36 12 = some ⟨303676972079916546529304263344478684,1956032127073330359239654123508996560⟩ := by decide +kernel
theorem chunk003_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 48 12 = some ⟨75187318457080523360952165461624485,562559579154589288274981929647521559⟩ := by decide +kernel
theorem chunk003_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 60 12 = some ⟨10815135763971412373659585113966092,94220434792136015745659967720764050⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk003_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 48 12 12 chunk003_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 36 12 24 chunk003_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 24 12 36 chunk003_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 12 12 48 chunk003_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 3 0 12 60 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
