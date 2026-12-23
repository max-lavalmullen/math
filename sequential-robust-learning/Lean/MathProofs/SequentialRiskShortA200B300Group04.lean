import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 0 8 = some ⟨1543742037064326594014291648564983174,30572103664102603784101452446571435323⟩ := by decide +kernel
theorem chunk008_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 8 8 = some ⟨4927549871935695840504669258124821939,45800959757054902405502602784440664575⟩ := by decide +kernel
theorem chunk008_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 16 8 = some ⟨953432918283442132296834926646945713,7615809609903689356549477250139578226⟩ := by decide +kernel
theorem chunk008_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 24 8 = some ⟨22606054538635941028261818361511909,205818881390536797698539069676402400⟩ := by decide +kernel
theorem chunk008_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 32 8 = some ⟨100140446370581281791254773260718,1337171370588048221888984086936202⟩ := by decide +kernel
theorem chunk008_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 40 8 = some ⟨95701166116364443259084051384,2081249193767164117691379537710⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk008_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 32 8 8 chunk008_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 24 8 16 chunk008_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 16 8 24 chunk008_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 8 8 32 chunk008_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 8 0 8 40 chunk008_00 h01
  exact h00
theorem chunk009_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 0 8 = some ⟨1140067972346476711252302641260013808,31395663884103101206314321693101240592⟩ := by decide +kernel
theorem chunk009_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 8 8 = some ⟨4884599611750253910885147994519539026,52541743923336190216153777626230164800⟩ := by decide +kernel
theorem chunk009_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 16 8 = some ⟨992385166543916602453767548462982526,8348037486066011214351972842892199509⟩ := by decide +kernel
theorem chunk009_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 24 8 = some ⟨22252068300640824221091655481386781,214596699853688506198134321929078237⟩ := by decide +kernel
theorem chunk009_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 32 8 = some ⟨88026354511330774001702234836038,1317717854295015769211703422964826⟩ := by decide +kernel
theorem chunk009_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 40 8 = some ⟨77908625786760171443586978050,2009428116240538366145759715042⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk009_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 32 8 8 chunk009_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 24 8 16 chunk009_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 16 8 24 chunk009_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 8 8 32 chunk009_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 9 0 8 40 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
