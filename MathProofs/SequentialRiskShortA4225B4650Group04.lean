import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 0 12 = some ⟨13645709656718144755144419320684824891,49934341228360758773237912822579236292⟩ := by decide +kernel
theorem chunk008_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 12 12 = some ⟨27623609392788015611447128605185450662,66318640852031969485526447256197049907⟩ := by decide +kernel
theorem chunk008_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 24 12 = some ⟨5159179296770445963987107004863578372,14218881455440743909799250888173692321⟩ := by decide +kernel
theorem chunk008_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 36 12 = some ⟨211345057564062559337611110803490047,827538514219143399448258383601173030⟩ := by decide +kernel
theorem chunk008_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 48 12 = some ⟨2339637143002670854021859268225023,14116826343447748070487428981701904⟩ := by decide +kernel
theorem chunk008_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 60 12 = some ⟨7456643281079684807418366664405,70567376509714721250294843696277⟩ := by decide +kernel
theorem chunk008_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 72 12 = some ⟨6974967763739433854610273541,104508462773467796958016457509⟩ := by decide +kernel
theorem chunk008_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 84 12 = some ⟨1920773061133906157951807,45901213530880126282388482⟩ := by decide +kernel
theorem chunk008_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 96 12 = some ⟨160070296307000564202,5925172725554788268357⟩ := by decide +kernel
theorem chunk008_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 108 12 = some ⟨3930270177836698,229787815413525370⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk008_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 96 12 12 chunk008_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 84 12 24 chunk008_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 72 12 36 chunk008_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 60 12 48 chunk008_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 48 12 60 chunk008_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 36 12 72 chunk008_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 24 12 84 chunk008_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 12 12 96 chunk008_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 8 0 12 108 chunk008_00 h01
  exact h00
theorem chunk009_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 0 12 = some ⟨17811767988998877197447101439792670005,58969832586076602900620732965495840079⟩ := by decide +kernel
theorem chunk009_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 12 12 = some ⟨33690729304310795744146758671817151453,73763334556080058915541455249338635379⟩ := by decide +kernel
theorem chunk009_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 24 12 = some ⟨5933582154213117452426516902942426598,15921387081655243576331852855246048208⟩ := by decide +kernel
theorem chunk009_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 36 12 = some ⟨234025907554480974318252780483849399,935546928450214127572660406271009481⟩ := by decide +kernel
theorem chunk009_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 48 12 = some ⟨2564156286434621499193354679638075,15957200882989032748651420237163519⟩ := by decide +kernel
theorem chunk009_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 60 12 = some ⟨8003721330730668542142312190780,79409247861668794575964294317107⟩ := by decide +kernel
theorem chunk009_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 72 12 = some ⟨7367449733500980777130830986,116420642574579743396088664246⟩ := by decide +kernel
theorem chunk009_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 84 12 = some ⟨2017913744413180072411356,50934878403165620274001838⟩ := by decide +kernel
theorem chunk009_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 96 12 = some ⟨166108547159101831775,6594649828231608782893⟩ := by decide +kernel
theorem chunk009_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 108 12 = some ⟨4048515166936965,254416305486574371⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk009_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 96 12 12 chunk009_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 84 12 24 chunk009_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 72 12 36 chunk009_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 60 12 48 chunk009_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 48 12 60 chunk009_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 36 12 72 chunk009_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 24 12 84 chunk009_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 12 12 96 chunk009_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 9 0 12 108 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
