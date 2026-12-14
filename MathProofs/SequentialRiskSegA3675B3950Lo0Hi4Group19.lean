import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 0 12 = some ⟨9933631080000898724254095257910519462,30851167517927337551262079190149252593⟩ := by decide +kernel
theorem chunk038_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 12 12 = some ⟨37495935666187731912892120166837625220,78228392003774218918940133428417805171⟩ := by decide +kernel
theorem chunk038_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 24 12 = some ⟨32732542665179082869685808028507995969,60916668514950912925074648699904103044⟩ := by decide +kernel
theorem chunk038_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 36 12 = some ⟨12018776859229312734242482761434116645,20662674293398961735624583299189826115⟩ := by decide +kernel
theorem chunk038_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 48 12 = some ⟨2031859400285887782744001185444468264,3731227956406467724596746511513127947⟩ := by decide +kernel
theorem chunk038_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 60 12 = some ⟨173998607461582128696047591114897431,421991682645687500368699235683925195⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk038_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 48 12 12 chunk038_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 36 12 24 chunk038_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 24 12 36 chunk038_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 12 12 48 chunk038_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 38 0 12 60 chunk038_00 h01
  exact h00
theorem chunk039_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 0 12 = some ⟨8976166288619872541859285481950717628,28412850179081897170982976563658567379⟩ := by decide +kernel
theorem chunk039_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 12 12 = some ⟨34335309492833193484868431861316750039,73575228421229301054824487578194186964⟩ := by decide +kernel
theorem chunk039_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 24 12 = some ⟨30498386971742322653906305662185576303,58612300266434530090238859058356068191⟩ := by decide +kernel
theorem chunk039_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 36 12 = some ⟨11229161200507517181345627296999301648,19953050635529231497991069428210416689⟩ := by decide +kernel
theorem chunk039_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 48 12 = some ⟨1922926143112211257932818235755432712,3508140818383453084442477925167299480⟩ := by decide +kernel
theorem chunk039_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 60 12 = some ⟨162787952298626495166014304713514916,393402431947453165832819113036485697⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk039_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 48 12 12 chunk039_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 36 12 24 chunk039_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 24 12 36 chunk039_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 12 12 48 chunk039_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 39 0 12 60 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
