import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 0 12 = some ⟨-7467126841895383451875430875528154238,-1442027316803249267036283014136552809⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 12 12 = some ⟨-30962172296951330595203552025068412126,-8304749558522600490293289853330847245⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 24 12 = some ⟨-37117185565594965213929507440896661650,-9424876500542177813182042118210131000⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 36 12 = some ⟨-21848885516667656716750658877602141985,-4896327121728752388334602346867743567⟩ := by decide +kernel
theorem chunk008_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 48 12 = some ⟨-7473309090841541378113253318330535370,-1457051504854801303616204302143137384⟩ := by decide +kernel
theorem chunk008_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 60 12 = some ⟨-1610291642090217125547927155209069937,-273250520824795559937941857540375999⟩ := by decide +kernel
theorem chunk008_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 72 12 = some ⟨-228411573094749506474049869288927431,-33977590427835695486363472020744898⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk008_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 60 12 12 chunk008_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 48 12 24 chunk008_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 36 12 36 chunk008_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 24 12 48 chunk008_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 12 12 60 chunk008_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 0 12 72 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 0 12 = some ⟨-9839608373608845075424708757647293364,-2194646081013781143712124086380205513⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 12 12 = some ⟨-39864301184805904236212568303364249174,-11754395305133198205518963632051110107⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 24 12 = some ⟨-45891484174637386978943896699585296823,-12588114964338302786804234485311301309⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 36 12 = some ⟨-25588811336036999765586538829165329982,-6146213826106980098220807323761381566⟩ := by decide +kernel
theorem chunk009_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 48 12 = some ⟨-8238898484343787270515267660610130825,-1719303721416732059751854626983577976⟩ := by decide +kernel
theorem chunk009_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 60 12 = some ⟨-1668632745426037089090384178180821603,-303249613510934813369249898379948604⟩ := by decide +kernel
theorem chunk009_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 72 12 = some ⟨-223059086073806753989634187068410577,-35592905387046914769533868721096396⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk009_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 60 12 12 chunk009_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 48 12 24 chunk009_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 36 12 36 chunk009_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 24 12 48 chunk009_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 12 12 60 chunk009_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 0 12 72 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
