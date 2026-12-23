import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 0 12 = some ⟨15532199260910100371354306195706307344,57466615451750657910106157419390600017⟩ := by decide +kernel
theorem chunk022_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 12 12 = some ⟨29753751137684607063233560598552243676,69165668066135368713518047105516806930⟩ := by decide +kernel
theorem chunk022_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 24 12 = some ⟨6673317825364672391106241108622328665,13954239594512321067340693283869910896⟩ := by decide +kernel
theorem chunk022_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 36 12 = some ⟨230959543718511768177546779038347302,856863362497931898724989786421360269⟩ := by decide +kernel
theorem chunk022_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 48 12 = some ⟨2099263232801065730211811714412283,14227332040191973723650642080744852⟩ := by decide +kernel
theorem chunk022_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 60 12 = some ⟨5605964359637189392443674874626,68844134824396677407137103824027⟩ := by decide +kernel
theorem chunk022_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 72 12 = some ⟨4590891086885628252682789695,102935911774729637930742239959⟩ := by decide +kernel
theorem chunk022_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 84 12 = some ⟨1130790299748935467130431,45878916327066798930126530⟩ := by decide +kernel
theorem chunk022_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 96 12 = some ⟨85037122551379762261,6331688806015039419495⟩ := by decide +kernel
theorem chunk022_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 108 12 = some ⟨1919450674428934,262375224795191765⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk022_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 96 12 12 chunk022_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 84 12 24 chunk022_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 72 12 36 chunk022_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 60 12 48 chunk022_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 48 12 60 chunk022_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 36 12 72 chunk022_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 24 12 84 chunk022_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 12 12 96 chunk022_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 22 0 12 108 chunk022_00 h01
  exact h00
theorem chunk023_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 0 12 = some ⟨13237032553958183722501598590450722885,51085122652907133211855965046100926606⟩ := by decide +kernel
theorem chunk023_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 12 12 = some ⟨25756822887270451864687242022551591151,64905908854096167024108121629942893409⟩ := by decide +kernel
theorem chunk023_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 24 12 = some ⟨5962137209353128944462556589530615575,13162455953346326235851305134814477965⟩ := by decide +kernel
theorem chunk023_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 36 12 = some ⟨212533669211697368661236170268188828,784044327961774439324573229958372226⟩ := by decide +kernel
theorem chunk023_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 48 12 = some ⟨1892800666348654320053478433602179,13014810241451351273590665293632831⟩ := by decide +kernel
theorem chunk023_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 60 12 = some ⟨5078388700989023389364845766380,63709126749095146975335227021953⟩ := by decide +kernel
theorem chunk023_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 72 12 = some ⟨4079356760940845674766013324,94035190287573755171340549160⟩ := by decide +kernel
theorem chunk023_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 84 12 = some ⟨1008667370281282365177784,42983112229748928023009845⟩ := by decide +kernel
theorem chunk023_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 96 12 = some ⟨74235843311378199687,5856277232294790756166⟩ := by decide +kernel
theorem chunk023_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 108 12 = some ⟨1682006723140999,246104164903135774⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk023_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 96 12 12 chunk023_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 84 12 24 chunk023_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 72 12 36 chunk023_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 60 12 48 chunk023_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 48 12 60 chunk023_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 36 12 72 chunk023_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 24 12 84 chunk023_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 12 12 96 chunk023_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 23 0 12 108 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
