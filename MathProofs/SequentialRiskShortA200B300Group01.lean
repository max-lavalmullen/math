import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 0 8 = some ⟨52177407901351694430492693608304352,2955783402933165018266620056762291844⟩ := by decide +kernel
theorem chunk002_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 8 8 = some ⟨199005664415751602079378190204840870,4835460984318748076511542862468629302⟩ := by decide +kernel
theorem chunk002_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 16 8 = some ⟨50155730408633094901384591353744396,1072080000962560622512857353252715134⟩ := by decide +kernel
theorem chunk002_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 24 8 = some ⟨1986426070424728888733854399012246,46353620150365106725235631029865353⟩ := by decide +kernel
theorem chunk002_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 32 8 = some ⟨18747983781842162657904460353241,458492043880370989689266387524349⟩ := by decide +kernel
theorem chunk002_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 40 8 = some ⟨38780071912058271823224445917,1070785633963950460937051800069⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk002_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 32 8 8 chunk002_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 24 8 16 chunk002_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 16 8 24 chunk002_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 8 8 32 chunk002_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 2 0 8 40 chunk002_00 h01
  exact h00
theorem chunk003_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 0 8 = some ⟨283071016653320525111689474506616973,5970082817173170435725111117701078304⟩ := by decide +kernel
theorem chunk003_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 8 8 = some ⟨718980814469640489038590175867266185,9915247769223035800332140693557962930⟩ := by decide +kernel
theorem chunk003_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 16 8 = some ⟨165230260524109785687046650628819637,2047463706456956296951570741347278559⟩ := by decide +kernel
theorem chunk003_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 24 8 = some ⟨6233664511409975791115685102838104,81196145694126337651550334843613790⟩ := by decide +kernel
theorem chunk003_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 32 8 = some ⟨49675284830983990931221735163105,725832521447166773419936096568678⟩ := by decide +kernel
theorem chunk003_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 40 8 = some ⟨91459972037717496768446444543,1569075584522090934473750178211⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk003_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 32 8 8 chunk003_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 24 8 16 chunk003_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 16 8 24 chunk003_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 8 8 32 chunk003_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 3 0 8 40 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
