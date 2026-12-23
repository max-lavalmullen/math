import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 0 12 = some ⟨222095697528203647700380964274465113,2417293457984469328334724248203124481⟩ := by decide +kernel
theorem chunk038_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 12 12 = some ⟨1025340987071084989013797088290572624,9030690482463898077602130699319851655⟩ := by decide +kernel
theorem chunk038_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 24 12 = some ⟨344572496678897763598994607685029982,2451902257025163557396980711272060800⟩ := by decide +kernel
theorem chunk038_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 36 12 = some ⟨18447474534892808239888293828034069,86460276847018089275833471650050311⟩ := by decide +kernel
theorem chunk038_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 48 12 = some ⟨229675862291031025212477863249589,957765425214690537640887448875058⟩ := by decide +kernel
theorem chunk038_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 60 12 = some ⟨555176299983922744462203656797,5050121965534107063559724618961⟩ := by decide +kernel
theorem chunk038_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 72 12 = some ⟨413060731302368160625075131,8154293473619485232650940706⟩ := by decide +kernel
theorem chunk038_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 84 12 = some ⟨93035602019035779124543,4034107027125257076758687⟩ := by decide +kernel
theorem chunk038_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 96 12 = some ⟨6399530530034281443,615774612478272042809⟩ := by decide +kernel
theorem chunk038_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 108 12 = some ⟨132354530048825,27943019635472448⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk038_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 96 12 12 chunk038_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 84 12 24 chunk038_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 72 12 36 chunk038_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 60 12 48 chunk038_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 48 12 60 chunk038_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 36 12 72 chunk038_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 24 12 84 chunk038_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 12 12 96 chunk038_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 38 0 12 108 chunk038_00 h01
  exact h00
theorem chunk039_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 0 12 = some ⟨150845558616559546736286937791651201,1810608413293615545406722155248559760⟩ := by decide +kernel
theorem chunk039_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 12 12 = some ⟨760297617624294691543616665748571650,7461076277484795950244134429851876250⟩ := by decide +kernel
theorem chunk039_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 24 12 = some ⟨257814046382838564355247393567690216,2098994867707489454323983227308831892⟩ := by decide +kernel
theorem chunk039_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 36 12 = some ⟨13888836608368901249163082405947562,73861010796510640860124259161136794⟩ := by decide +kernel
theorem chunk039_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 48 12 = some ⟨187731006758670714119092286668526,764894841387246579173802906460694⟩ := by decide +kernel
theorem chunk039_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 60 12 = some ⟨447983632814892198758615844253,4017743379474239501191265191066⟩ := by decide +kernel
theorem chunk039_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 72 12 = some ⟨329365360654006663980131025,6569382181049447260242433822⟩ := by decide +kernel
theorem chunk039_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 84 12 = some ⟨73732926352658468391693,3287835909330222789800732⟩ := by decide +kernel
theorem chunk039_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 96 12 = some ⟨5139695962699326027,492556958021227140662⟩ := by decide +kernel
theorem chunk039_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 108 12 = some ⟨104818202739867,22990826687875434⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk039_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 96 12 12 chunk039_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 84 12 24 chunk039_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 72 12 36 chunk039_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 60 12 48 chunk039_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 48 12 60 chunk039_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 36 12 72 chunk039_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 24 12 84 chunk039_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 12 12 96 chunk039_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 39 0 12 108 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
