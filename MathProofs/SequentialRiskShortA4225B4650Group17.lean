import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 0 12 = some ⟨893173952158443237215491518016956883,6900821296774220477487788836936807169⟩ := by decide +kernel
theorem chunk034_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 12 12 = some ⟨3042997285604992580617140659172674731,18148529522844117855283353490841254536⟩ := by decide +kernel
theorem chunk034_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 24 12 = some ⟨915028169612105974822003676936008519,4441991383622869749227190040216821532⟩ := by decide +kernel
theorem chunk034_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 36 12 = some ⟨48095793141212490428726567800799407,162179387652766017407080662491204248⟩ := by decide +kernel
theorem chunk034_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 48 12 = some ⟨465242424918044534300247502017535,2298671055177024643535957980933999⟩ := by decide +kernel
theorem chunk034_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 60 12 = some ⟨1145744342898098387399275316247,11891399029952090862792366517278⟩ := by decide +kernel
theorem chunk034_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 72 12 = some ⟨880043737309565170011103638,18916541198305376218907935364⟩ := by decide +kernel
theorem chunk034_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 84 12 = some ⟨202463629254374604770966,9027917944769959046042886⟩ := by decide +kernel
theorem chunk034_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 96 12 = some ⟨14163760764574117790,1332836420221263098112⟩ := by decide +kernel
theorem chunk034_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 108 12 = some ⟨302905580263692,59790507800461733⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk034_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 96 12 12 chunk034_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 84 12 24 chunk034_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 72 12 36 chunk034_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 60 12 48 chunk034_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 48 12 60 chunk034_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 36 12 72 chunk034_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 24 12 84 chunk034_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 12 12 96 chunk034_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 34 0 12 108 chunk034_00 h01
  exact h00
theorem chunk035_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 0 12 = some ⟨639044487349980349202101384376984181,5406462562797305685306170238942432290⟩ := by decide +kernel
theorem chunk035_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 12 12 = some ⟨2327833630414390667844012358560529521,15441682566997038297430625131742768227⟩ := by decide +kernel
theorem chunk035_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 24 12 = some ⟨711473148889315312860908611732544041,3850027961842842365482639244164526439⟩ := by decide +kernel
theorem chunk035_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 36 12 = some ⟨37514947397735496925277591067924141,139785094538834699298933772948033997⟩ := by decide +kernel
theorem chunk035_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 48 12 = some ⟨383076121014664633529663902002571,1879376343329043533141607938906627⟩ := by decide +kernel
theorem chunk035_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 60 12 = some ⟨946316910093753584992236449944,9760551549748962734501844840524⟩ := by decide +kernel
theorem chunk035_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 72 12 = some ⟨715069441882791224905953513,15402986060544579079260234058⟩ := by decide +kernel
theorem chunk035_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 84 12 = some ⟨165576346711988580311602,7503778356717552707930814⟩ := by decide +kernel
theorem chunk035_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 96 12 = some ⟨11588981818881084476,1121063087704501973928⟩ := by decide +kernel
theorem chunk035_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 108 12 = some ⟨241529948148578,49905849582447232⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk035_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 96 12 12 chunk035_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 84 12 24 chunk035_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 72 12 36 chunk035_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 60 12 48 chunk035_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 48 12 60 chunk035_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 36 12 72 chunk035_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 24 12 84 chunk035_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 12 12 96 chunk035_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 35 0 12 108 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
