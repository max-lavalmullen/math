import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 0 12 = some ⟨7496159329867449434676490005142868717,33851405077995228066512324633247596269⟩ := by decide +kernel
theorem chunk026_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 12 12 = some ⟨16418488402189063080886371434847184933,50478569347565771930190949748337171654⟩ := by decide +kernel
theorem chunk026_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 24 12 = some ⟨4150863333904120723584980647684288182,10482895904609466084619514703715827481⟩ := by decide +kernel
theorem chunk026_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 36 12 = some ⟨163231094475172121829551151920932924,548584905108506193011919554378345784⟩ := by decide +kernel
theorem chunk026_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 48 12 = some ⟨1423126636324867839974917113632831,9145098087371406571541604273195884⟩ := by decide +kernel
theorem chunk026_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 60 12 = some ⟨3671850765833981150315576282075,45074122599331438116233817009979⟩ := by decide +kernel
theorem chunk026_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 72 12 = some ⟨2931027689954153454942462168,67654562790107008635390237368⟩ := by decide +kernel
theorem chunk026_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 84 12 = some ⟨711033370120435272950100,31255230065912060575240045⟩ := by decide +kernel
theorem chunk026_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 96 12 = some ⟨52273972171123542151,4375985089182977128741⟩ := by decide +kernel
theorem chunk026_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 108 12 = some ⟨1163981373590035,185925533077042506⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk026_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 96 12 12 chunk026_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 84 12 24 chunk026_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 72 12 36 chunk026_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 60 12 48 chunk026_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 48 12 60 chunk026_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 36 12 72 chunk026_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 24 12 84 chunk026_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 12 12 96 chunk026_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 26 0 12 108 chunk026_00 h01
  exact h00
theorem chunk027_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 0 12 = some ⟨6052259401360157374787218153146432529,28786163752353686677661412721288668667⟩ := by decide +kernel
theorem chunk027_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 12 12 = some ⟨13675480962537191266611503559870761211,45499541634970441469018403163098015803⟩ := by decide +kernel
theorem chunk027_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 24 12 = some ⟨3522967192226241041123119176296494811,9534262349853980277378854276771093639⟩ := by decide +kernel
theorem chunk027_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 36 12 = some ⟨144891525587253367603594028347886787,469968392415823010707851725082502372⟩ := by decide +kernel
theorem chunk027_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 48 12 = some ⟨1245371625500826193803020356302169,7814925401793069628336976993251892⟩ := by decide +kernel
theorem chunk027_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 60 12 = some ⟨3221102779795489377756503824733,38737650964490338545704858938891⟩ := by decide +kernel
theorem chunk027_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 72 12 = some ⟨2555738955726568656928053526,58826853362638635315102933105⟩ := by decide +kernel
theorem chunk027_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 84 12 = some ⟨612939999486823332728407,27319503377453109048524900⟩ := by decide +kernel
theorem chunk027_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 96 12 = some ⟨44403347120960352633,3858811715244972899698⟩ := by decide +kernel
theorem chunk027_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 108 12 = some ⟨977816871722056,164653373224429225⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk027_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 96 12 12 chunk027_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 84 12 24 chunk027_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 72 12 36 chunk027_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 60 12 48 chunk027_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 48 12 60 chunk027_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 36 12 72 chunk027_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 24 12 84 chunk027_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 12 12 96 chunk027_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 27 0 12 108 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
