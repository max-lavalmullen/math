import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 0 12 = some ⟨678247287003058281293901039886681645,3053737517420554880966786829722662234⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 12 12 = some ⟨3147128464457249962377686441338460846,12668527160029022271916803446706941855⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 24 12 = some ⟨2705954201593124728160293310835475920,14487080562401133476457076603944292855⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 36 12 = some ⟨1092403484777754807359883222566682356,8075972347558163630771661073651042204⟩ := by decide +kernel
theorem chunk006_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 48 12 = some ⟨302326180229950257222638104245402032,2931797109107846697094051911304611512⟩ := by decide +kernel
theorem chunk006_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 60 12 = some ⟨56599880473331436854209508234201423,719437515501275528265108440519314699⟩ := by decide +kernel
theorem chunk006_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 72 12 = some ⟨9368601550569101665604919744340688,124017718352626545776575650794711605⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk006_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 60 12 12 chunk006_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 48 12 24 chunk006_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 36 12 36 chunk006_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 24 12 48 chunk006_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 12 12 60 chunk006_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 0 12 72 chunk006_00 h01
  exact h00
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 0 12 = some ⟨604380245467856226848880477815936706,4159740938664889008797316498410768950⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 12 12 = some ⟨2846430526187711726714325600155598615,15967350981364432645099892380243915406⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 24 12 = some ⟨1733324656053603679292060754369377308,16707834079326734742626378581581837391⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 36 12 = some ⟨480828234422859692873116626839552915,8566568505165211897510266190295268621⟩ := by decide +kernel
theorem chunk007_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 48 12 = some ⟨179117582896612906065541597661688106,2992509914570969175251713314745641646⟩ := by decide +kernel
theorem chunk007_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 60 12 = some ⟨49395302179149534928984515650529429,744208379457294402892380561942196164⟩ := by decide +kernel
theorem chunk007_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 72 12 = some ⟨11482539883019445760515116423124125,133149448305245087402995580355160868⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk007_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 60 12 12 chunk007_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 48 12 24 chunk007_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 36 12 36 chunk007_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 24 12 48 chunk007_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 12 12 60 chunk007_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 0 12 72 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
