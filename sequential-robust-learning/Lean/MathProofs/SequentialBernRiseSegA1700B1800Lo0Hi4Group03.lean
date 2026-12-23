import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 0 12 = some ⟨-3815363327828545528758548624305345932,-485498582279204021114066853536463801⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 12 12 = some ⟨-16490452471681445935982751206047624491,-3293347722020718158933581976667158895⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 24 12 = some ⟨-21235633816720954102369265480741765266,-4195685391521718649554505898304455030⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 36 12 = some ⟨-13854167217988585828033493482104849238,-2463853866483693294523134543229768787⟩ := by decide +kernel
theorem chunk006_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 48 12 = some ⟨-5357086428423176843737262143049373231,-836825952931803311902087618823293177⟩ := by decide +kernel
theorem chunk006_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 60 12 = some ⟨-1311493913854847902092715346786747409,-178545926454895775176889637880366148⟩ := by decide +kernel
theorem chunk006_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 72 12 = some ⟨-212546852779001113262695035560325411,-25037705500714739361016178565410250⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk006_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 60 12 12 chunk006_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 48 12 24 chunk006_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 36 12 36 chunk006_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 24 12 48 chunk006_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 12 12 60 chunk006_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 0 12 72 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 0 12 = some ⟨-5434652337398304857150370304800934198,-895016234269380940316927159285458499⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 12 12 = some ⟨-23158091458731773115960492533290948985,-5450135159387521156649961714038257350⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 24 12 = some ⟨-28898231692053277263665243446414455128,-6538911271065109625619925248493116031⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 36 12 = some ⟨-17882884715047432890730998430121193541,-3631674251551620609676689432301815196⟩ := by decide +kernel
theorem chunk007_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 48 12 = some ⟨-6510269643099587523232013473320085788,-1150558065329027034488614541055040451⟩ := by decide +kernel
theorem chunk007_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 60 12 = some ⟨-1497870463237639914733130951370216485,-229480904216997629540899136894641552⟩ := by decide +kernel
theorem chunk007_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 72 12 = some ⟨-226718178455608819921496096861810976,-30315584516986573465296604788453045⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk007_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 60 12 12 chunk007_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 48 12 24 chunk007_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 36 12 36 chunk007_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 24 12 48 chunk007_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 12 12 60 chunk007_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 0 12 72 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
