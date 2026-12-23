import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 0 12 = some ⟨6218268083850609879947835178278020210,49266675133828670923394473862984622622⟩ := by decide +kernel
theorem chunk018_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 12 12 = some ⟨8448263494072590531936976189304715010,34302203829244093613200564262477076431⟩ := by decide +kernel
theorem chunk018_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 24 12 = some ⟨504676243023459192160539396500886436,1931748182061421728629592149061688532⟩ := by decide +kernel
theorem chunk018_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 36 12 = some ⟨1247818287759681734036661204806599,17830195891762853457298241974037885⟩ := by decide +kernel
theorem chunk018_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 48 12 = some ⟨327231829542671410724127190117,17883531266719187868857828996352⟩ := by decide +kernel
theorem chunk018_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 60 12 = some ⟨9402703045442297875774626,2003092034663998476203761904⟩ := by decide +kernel
theorem chunk018_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 72 12 = some ⟨29012413195535977508,23667340319466430780440⟩ := by decide +kernel
theorem chunk018_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 84 12 = some ⟨9785620922261,31529666246653697⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk018_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 72 12 12 chunk018_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 60 12 24 chunk018_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 48 12 36 chunk018_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 36 12 48 chunk018_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 24 12 60 chunk018_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 12 12 72 chunk018_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 18 0 12 84 chunk018_00 h01
  exact h00
theorem chunk019_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 0 12 = some ⟨4424225631713167886538944845556374803,40407275829060786332522236181720983392⟩ := by decide +kernel
theorem chunk019_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 12 12 = some ⟨6409870508896380706890002566116407961,30616752140147531177751713040156479368⟩ := by decide +kernel
theorem chunk019_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 24 12 = some ⟨446556713422735004072857123949724378,1588327381784370812365504778233450710⟩ := by decide +kernel
theorem chunk019_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 36 12 = some ⟨1103043469851148188995644903163377,14910092078176609773521014356742214⟩ := by decide +kernel
theorem chunk019_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 48 12 = some ⟨293569504105916868510099476875,15536821396079700249562551710174⟩ := by decide +kernel
theorem chunk019_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 60 12 = some ⟨8540416371555789820861331,1797213849955382142063613344⟩ := by decide +kernel
theorem chunk019_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 72 12 = some ⟨26669488444736160346,22823441649424131857450⟩ := by decide +kernel
theorem chunk019_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 84 12 = some ⟨9086511685911,31437013134796451⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk019_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 72 12 12 chunk019_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 60 12 24 chunk019_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 48 12 36 chunk019_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 36 12 48 chunk019_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 24 12 60 chunk019_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 12 12 72 chunk019_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 19 0 12 84 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
