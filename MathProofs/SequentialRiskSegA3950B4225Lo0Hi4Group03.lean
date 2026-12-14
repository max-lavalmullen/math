import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 0 12 = some ⟨5222954111106586260957064898000786719,21387909581600240173826854626717719592⟩ := by decide +kernel
theorem chunk006_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 12 12 = some ⟨19670650124204732626327194043995637989,56536119008549998323656750194789263385⟩ := by decide +kernel
theorem chunk006_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 24 12 = some ⟨12346230511973500203219118097331228143,33670593685105742998963213843407675911⟩ := by decide +kernel
theorem chunk006_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 36 12 = some ⟨2759872644891737849666173776461017242,8175350846063059591781631712791716449⟩ := by decide +kernel
theorem chunk006_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 48 12 = some ⟨273067322314571802359374411047092846,964404480254524352337894773087787776⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk006_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 36 12 12 chunk006_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 24 12 24 chunk006_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 12 12 36 chunk006_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 6 0 12 48 chunk006_00 h01
  exact h00
theorem chunk007_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 0 12 = some ⟨7683761776389819764277128467943691430,28498245840688381993666907670542337392⟩ := by decide +kernel
theorem chunk007_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 12 12 = some ⟨28318052285201018161343562397404827940,69910906799432239927758137545009817669⟩ := by decide +kernel
theorem chunk007_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 24 12 = some ⟨16705402474931653373370916859810299552,40141560735379920799873900230339078924⟩ := by decide +kernel
theorem chunk007_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 36 12 = some ⟨3529543854491377576923625858510375634,9607529480888780523134488843887074930⟩ := by decide +kernel
theorem chunk007_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 48 12 = some ⟨333654745507304333443198656594181957,1130766525864444369830579729844074279⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk007_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 36 12 12 chunk007_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 24 12 24 chunk007_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 12 12 36 chunk007_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 7 0 12 48 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
