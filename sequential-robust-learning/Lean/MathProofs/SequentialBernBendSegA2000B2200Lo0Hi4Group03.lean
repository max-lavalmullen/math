import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 0 12 = some ⟨777975027604808032430273319382800843,3251508292430526601047298459856699815⟩ := by decide +kernel
theorem chunk006_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 12 12 = some ⟨3575121033046988644174522223825636751,13975729253233117137700295574587440352⟩ := by decide +kernel
theorem chunk006_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 24 12 = some ⟨3189659581742200486578276927251206259,16800722699763799137415277856749763712⟩ := by decide +kernel
theorem chunk006_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 36 12 = some ⟨1309466224952675711543065365906071370,9941661344372111076752331677208084572⟩ := by decide +kernel
theorem chunk006_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 48 12 = some ⟨341538638442473287646658842891508600,3703471098401100511345432038214670131⟩ := by decide +kernel
theorem chunk006_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 60 12 = some ⟨58614306765267829349159129074819591,899724276770509663733303763260189175⟩ := by decide +kernel
theorem chunk006_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 6 72 12 = some ⟨7581391644461596243022008972491839,150314033925343379971806119216561109⟩ := by decide +kernel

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
theorem chunk007_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 0 12 = some ⟨814406145199781923073169933990316358,4513958079080672015388789676141585338⟩ := by decide +kernel
theorem chunk007_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 12 12 = some ⟨3669076014924695562956567341121931643,18346121370387426457254715064205375269⟩ := by decide +kernel
theorem chunk007_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 24 12 = some ⟨2524637454215888731910239977527422290,20549359670854199489418840996324611135⟩ := by decide +kernel
theorem chunk007_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 36 12 = some ⟨750900144399732953273179365082837102,11227460589164876654219964732793424329⟩ := by decide +kernel
theorem chunk007_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 48 12 = some ⟨202476371866829073401251842629061359,3962799442791077133783225916224650198⟩ := by decide +kernel
theorem chunk007_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 60 12 = some ⟨41694246129594834559926356733212483,937829870720435240499691560553087290⟩ := by decide +kernel
theorem chunk007_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 7 72 12 = some ⟨7584975242675245596439472131025553,155986546333156681713565570408056403⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
