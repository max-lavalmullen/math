import MathProofs.SequentialPowerLatticeW37
import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 0 12 = some ⟨2190092704597537559083549789455963845,6176587669821092245861647323660941365⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk008_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 12 12 = some ⟨8756927363625033107498139556427459546,23053484986944644396213051198492918435⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk008_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 24 12 = some ⟨7339442482016934933982938546748817784,21630665147155002172581611269902123948⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk008_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 36 12 = some ⟨2835675724809565408175293464190054845,9186179574517556179145099122206377364⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk008_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 48 12 = some ⟨630635889698567724393919448505015685,2163612664795473208858768899468898538⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk008_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 60 12 = some ⟨85806512651127779560666924783918301,310533196389640014968037936661221110⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk008_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 48 12 12 chunk008_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 36 12 24 chunk008_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 24 12 36 chunk008_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 12 12 48 chunk008_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 8 0 12 60 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 0 12 = some ⟨2843061858678158739061432977253401167,7776824969086654255574128400631366818⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk009_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 12 12 = some ⟨11026765872152186479188403990890133988,27891855660445548219965610483769869092⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk009_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 24 12 = some ⟨8894773745306629344335660215533782450,25093673927485277238578025598350985465⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk009_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 36 12 = some ⟨3390022619594453250441562402647253841,10310155183458854313014468491409724099⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk009_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 48 12 = some ⟨756090795444829416736868987368244142,2400869529827704104225358971608632514⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel
theorem chunk009_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 60 12 = some ⟨102785453597257402380729650250779201,344857770604330274212788152094413013⟩ := by rw [← latticeEvalFastW37_eq]; decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk009_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 48 12 12 chunk009_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 36 12 24 chunk009_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 24 12 36 chunk009_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 12 12 48 chunk009_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 9 0 12 60 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
