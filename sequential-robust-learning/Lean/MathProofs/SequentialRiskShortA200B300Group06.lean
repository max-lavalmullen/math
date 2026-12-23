import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 0 8 = some ⟨36095645645142688961368878034910801,29954659847788747620408114647106779811⟩ := by decide +kernel
theorem chunk012_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 8 8 = some ⟨2932556195713353340870133792598884332,62478588527618592838898059292363668248⟩ := by decide +kernel
theorem chunk012_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 16 8 = some ⟨966701297855154032283832016842381304,9768835372704545428449828741612770781⟩ := by decide +kernel
theorem chunk012_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 24 8 = some ⟨17649353228216611126818691973945219,225062752421815498379386857857400429⟩ := by decide +kernel
theorem chunk012_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 32 8 = some ⟨51406549836417558503930636358649,1197654534547505622306425580127596⟩ := by decide +kernel
theorem chunk012_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 40 8 = some ⟨35169208661079394399607084560,1639428515022495700738540469620⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk012_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 32 8 8 chunk012_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 24 8 16 chunk012_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 16 8 24 chunk012_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 8 8 32 chunk012_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 12 0 8 40 chunk012_00 h01
  exact h00
theorem chunk013_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 0 8 = some ⟨0,23800043418879767246849182977172359796⟩ := by decide +kernel
theorem chunk013_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 8 8 = some ⟨2105032790469912447165865651845234865,61221514808128104253622537435118514200⟩ := by decide +kernel
theorem chunk013_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 16 8 = some ⟨890537905398221656292425698753143539,9940088344400382035649238309342712930⟩ := by decide +kernel
theorem chunk013_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 24 8 = some ⟨15528265427759119139058254556790127,220206402507321351191592263026403128⟩ := by decide +kernel
theorem chunk013_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 32 8 = some ⟨42946228665094017776655086219172,1112160078387382472169765209776293⟩ := by decide +kernel
theorem chunk013_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 40 8 = some ⟨26788889901501583222239981876,1458998352335982698367996698863⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk013_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 32 8 8 chunk013_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 24 8 16 chunk013_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 16 8 24 chunk013_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 8 8 32 chunk013_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 13 0 8 40 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
