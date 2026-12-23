import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 0 12 = some ⟨11119942954192845763893950677401380353,45398764838646188257960449896794577368⟩ := by decide +kernel
theorem chunk024_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 12 12 = some ⟨22476565648439869794537273527402715928,60420618829735664218614446459580182371⟩ := by decide +kernel
theorem chunk024_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 24 12 = some ⟨5419242617946947955243281167134118099,12359340060316847307276680231651663459⟩ := by decide +kernel
theorem chunk024_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 36 12 = some ⟨196572326282083738411080643551365120,706900526846786212571920911989325919⟩ := by decide +kernel
theorem chunk024_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 48 12 = some ⟨1748883976128938880035799955844958,11699647388319535094772740350079758⟩ := by decide +kernel
theorem chunk024_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 60 12 = some ⟨4657867432664600615872154143997,57984255449526155917703052260870⟩ := by decide +kernel
theorem chunk024_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 72 12 = some ⟨3689658548249330519796070482,85745024439332064038241455893⟩ := by decide +kernel
theorem chunk024_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 84 12 = some ⟨905038995683866741559284,39284470365339520710358279⟩ := by decide +kernel
theorem chunk024_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 96 12 = some ⟨67430483537630394576,5406974640997387633174⟩ := by decide +kernel
theorem chunk024_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 108 12 = some ⟨1481977257609810,225552605976450411⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk024_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 96 12 12 chunk024_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 84 12 24 chunk024_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 72 12 36 chunk024_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 60 12 48 chunk024_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 48 12 60 chunk024_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 36 12 72 chunk024_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 24 12 84 chunk024_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 12 12 96 chunk024_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 24 0 12 108 chunk024_00 h01
  exact h00
theorem chunk025_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 0 12 = some ⟨9238967899905622521981262041187003804,39400459421441760729902669322906219640⟩ := by decide +kernel
theorem chunk025_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 12 12 = some ⟨19340440098079167307333929993039420803,55586495996462166261019799172618383235⟩ := by decide +kernel
theorem chunk025_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 24 12 = some ⟨4768387946998869117096581128869252538,11478645096116797652787085854489072252⟩ := by decide +kernel
theorem chunk025_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 36 12 = some ⟨180585957427141617649650573174788542,627477333388981562448460920832140776⟩ := by decide +kernel
theorem chunk025_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 48 12 = some ⟨1586381661414209351167630320503931,10360997524861159313522854732458390⟩ := by decide +kernel
theorem chunk025_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 60 12 = some ⟨4176649881723749161055434264036,51305175461821806554250533372242⟩ := by decide +kernel
theorem chunk025_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 72 12 = some ⟨3320049926653927314755277509,77634093783012654420478333580⟩ := by decide +kernel
theorem chunk025_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 84 12 = some ⟨811888191824893708506577,35304914717115349525233174⟩ := by decide +kernel
theorem chunk025_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 96 12 = some ⟨59178054150143077122,4861010140011173001451⟩ := by decide +kernel
theorem chunk025_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 108 12 = some ⟨1321957827384649,207180138939810536⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk025_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 96 12 12 chunk025_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 84 12 24 chunk025_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 72 12 36 chunk025_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 60 12 48 chunk025_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 48 12 60 chunk025_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 36 12 72 chunk025_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 24 12 84 chunk025_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 12 12 96 chunk025_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 25 0 12 108 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
