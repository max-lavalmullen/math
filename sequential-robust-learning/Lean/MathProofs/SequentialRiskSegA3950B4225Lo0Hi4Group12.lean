import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 0 12 = some ⟨8499009164944807534025695928702445621,30217039703424601836546759699138283871⟩ := by decide +kernel
theorem chunk024_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 12 12 = some ⟨27231234182849600864587767200496934858,67861030545875734278170946253860925761⟩ := by decide +kernel
theorem chunk024_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 24 12 = some ⟨17047231118369970486208169793659693398,39112855003022454043103488337827777581⟩ := by decide +kernel
theorem chunk024_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 36 12 = some ⟨3579339039167129454733630017560054484,7794598965578748428666173181201413135⟩ := by decide +kernel
theorem chunk024_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 48 12 = some ⟨263735516388326258052263637767392143,777950496287089844748595317327695731⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk024_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 36 12 12 chunk024_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 24 12 24 chunk024_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 12 12 36 chunk024_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 24 0 12 48 chunk024_00 h01
  exact h00
theorem chunk025_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 0 12 = some ⟨6970263583394094142114891423955839393,25669318944411687465057248965641865515⟩ := by decide +kernel
theorem chunk025_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 12 12 = some ⟨23063613276889680431258745816291944600,60627419718710793219068535177520638431⟩ := by decide +kernel
theorem chunk025_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 24 12 = some ⟨14808643908922515189128618783509503888,36145788549464586813091854171050613225⟩ := by decide +kernel
theorem chunk025_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 36 12 = some ⟨3135064974586921880481236210466534996,7126131183804512377656039826446261465⟩ := by decide +kernel
theorem chunk025_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 48 12 = some ⟨235397310155836623324206508435347413,679913758679802336064086266063697336⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk025_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 36 12 12 chunk025_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 24 12 24 chunk025_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 12 12 36 chunk025_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 25 0 12 48 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
