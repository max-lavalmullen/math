import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 0 12 = some ⟨250706358972711145161384116935550332,5268248209507474727780360101015239482⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 12 12 = some ⟨1263859194890494641050997347125308266,18539406612392848128923368703543462961⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 24 12 = some ⟨-1008855406999459810657506560479829974,17565029297457559469522061443667167529⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 36 12 = some ⟨-1012485851445472604047927193769774644,8240345319539971868282305061514592507⟩ := by decide +kernel
theorem chunk008_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 48 12 = some ⟨4210460165893662776668958911630423,2907279590307270394410841756372435080⟩ := by decide +kernel
theorem chunk008_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 60 12 = some ⟨47746805999116367596271186004820988,762855030432529192508209996683319183⟩ := by decide +kernel
theorem chunk008_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 72 12 = some ⟨15037996053100367256120348676706355,143570688056374869787563232762642548⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk008_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 60 12 12 chunk008_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 48 12 24 chunk008_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 36 12 36 chunk008_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 24 12 48 chunk008_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 12 12 60 chunk008_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 0 12 72 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 0 12 = some ⟨-849722867896136536037254963507993031,6294877766768985863041781872082008635⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 12 12 = some ⟨-3452159770428652367925020741122047895,19856558610739864686494707227404850998⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 24 12 = some ⟨-7223315718866346072089765625787861310,16760964880889547058421250646855502713⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 36 12 = some ⟨-3416275444081855767565496605129075387,7297698146119879603269357631170950578⟩ := by decide +kernel
theorem chunk009_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 48 12 = some ⟨-269148671372114359716467206454768035,2747867090918444626120370773623577784⟩ := by decide +kernel
theorem chunk009_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 60 12 = some ⟨53527619931508384508869680471855955,791908911229426653131464490703221817⟩ := by decide +kernel
theorem chunk009_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 72 12 = some ⟨19352056917576609478864827981672781,155739297946412378314275708305952956⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk009_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 60 12 12 chunk009_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 48 12 24 chunk009_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 36 12 36 chunk009_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 24 12 48 chunk009_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 12 12 60 chunk009_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 0 12 72 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
