import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 0 12 = some ⟨6394049023750151668000448559065060322,21389951690776781996457823738752950785⟩ := by decide +kernel
theorem chunk042_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 12 12 = some ⟨25733193677917016221885886791808448183,59869557609808021934494423348860129579⟩ := by decide +kernel
theorem chunk042_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 24 12 = some ⟨24238076122272426356374506605485423661,51361939610527341896337192071466907258⟩ := by decide +kernel
theorem chunk042_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 36 12 = some ⟨9003329326144217080552195934847007635,17707775061949757640998693224600419024⟩ := by decide +kernel
theorem chunk042_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 48 12 = some ⟨1576812597156548094675391210248781767,2913108684264430979042864200275120837⟩ := by decide +kernel
theorem chunk042_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 60 12 = some ⟨132477313243676371064859240107621858,311057680617305269833371552039144250⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk042_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 48 12 12 chunk042_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 36 12 24 chunk042_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 24 12 36 chunk042_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 12 12 48 chunk042_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 42 0 12 60 chunk042_00 h01
  exact h00
theorem chunk043_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 0 12 = some ⟨5629098192627276272355350452383249738,19235504673639065484281938163597458587⟩ := by decide +kernel
theorem chunk043_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 12 12 = some ⟨23174094013824060300271659947117222861,55440992283757512743164884788563291173⟩ := by decide +kernel
theorem chunk043_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 24 12 = some ⟨22332116270203557698734568837809576422,48832674098423295949665122513087677988⟩ := by decide +kernel
theorem chunk043_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 36 12 = some ⟨8328348431933217188244075773376381420,16899972329846662020176713827949994102⟩ := by decide +kernel
theorem chunk043_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 48 12 = some ⟨1461331430011595907468017648267793063,2733739673462960743888723930340446393⟩ := by decide +kernel
theorem chunk043_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 60 12 = some ⟨123460690757681501530094826146619458,285272308403601806561983603129725644⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk043_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 48 12 12 chunk043_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 36 12 24 chunk043_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 24 12 36 chunk043_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 12 12 48 chunk043_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 43 0 12 60 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
