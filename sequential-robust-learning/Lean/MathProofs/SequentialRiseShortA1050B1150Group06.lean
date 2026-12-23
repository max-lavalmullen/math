import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 0 12 = some ⟨-120394205774133222751360297449194814860,-2366861084296902724862580930405220700⟩ := by decide +kernel
theorem chunk012_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 12 12 = some ⟨-156030281688983034720131593658942151815,-18642796424869530047312332036811947718⟩ := by decide +kernel
theorem chunk012_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 24 12 = some ⟨-20339776616415376827688220355478245337,-1249469174259842556401058034619675245⟩ := by decide +kernel
theorem chunk012_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 36 12 = some ⟨-479431978235312586242220509563422613,-10435664390258443191593643100270282⟩ := by decide +kernel
theorem chunk012_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 48 12 = some ⟨-3005718379241452539476326175639658,-11762032853328734237406200842897⟩ := by decide +kernel
theorem chunk012_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 60 12 = some ⟨-6196058542113961488842241648955,206445187655172818588511939692⟩ := by decide +kernel
theorem chunk012_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 72 12 = some ⟨-4440605364687848307869799963,406469776399298200882246907⟩ := by decide +kernel
theorem chunk012_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 84 12 = some ⟨-1127666062941772064959728,162443117050470064112609⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk012_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 72 12 12 chunk012_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 60 12 24 chunk012_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 48 12 36 chunk012_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 36 12 48 chunk012_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 24 12 60 chunk012_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 12 12 72 chunk012_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 12 0 12 84 chunk012_00 h01
  exact h00
theorem chunk013_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 0 12 = some ⟨-150628949334806377203914990819893363705,-4813535654092312625449741258281795926⟩ := by decide +kernel
theorem chunk013_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 12 12 = some ⟨-182888023217305543997639795795078790280,-25529134112873820564787487290733922864⟩ := by decide +kernel
theorem chunk013_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 24 12 = some ⟨-21111835261066955772568643096522828001,-1596123999150750463028277517857052630⟩ := by decide +kernel
theorem chunk013_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 36 12 = some ⟨-415485921533218082824080656754355946,-12972254141007331402739753292406891⟩ := by decide +kernel
theorem chunk013_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 48 12 = some ⟨-2220102918639451012369289555132802,-20781998490598390190627095676492⟩ := by decide +kernel
theorem chunk013_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 60 12 = some ⟨-3805015386537610299882073487503,809462969985447548671320674⟩ := by decide +kernel
theorem chunk013_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 72 12 = some ⟨-2329695879602555429420480505,101409629652146317370852430⟩ := by decide +kernel
theorem chunk013_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 84 12 = some ⟨-509171775850571539027268,49308165685656645540676⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk013_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 72 12 12 chunk013_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 60 12 24 chunk013_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 48 12 36 chunk013_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 36 12 48 chunk013_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 24 12 60 chunk013_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 12 12 72 chunk013_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 13 0 12 84 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
