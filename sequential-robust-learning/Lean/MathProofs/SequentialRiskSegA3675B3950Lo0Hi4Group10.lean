import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 0 12 = some ⟨16702828669747055487192832879462465221,46258661523022795455927813752796693008⟩ := by decide +kernel
theorem chunk020_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 12 12 = some ⟨68064260468219341699200103972099436063,113608117821398798969917987620128671978⟩ := by decide +kernel
theorem chunk020_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 24 12 = some ⟨53948318807848953255891207097429454866,77989084478728435091606209129536133575⟩ := by decide +kernel
theorem chunk020_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 36 12 = some ⟨17583032036498534580100525244586355904,29697937809598271087401709101547635181⟩ := by decide +kernel
theorem chunk020_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 48 12 = some ⟨3158918819150997329961291489258242359,6519574156682676369331754128502222557⟩ := by decide +kernel
theorem chunk020_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 60 12 = some ⟨336151568902918483049394078576321174,858725116790720048252451508521246664⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk020_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 48 12 12 chunk020_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 36 12 24 chunk020_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 24 12 36 chunk020_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 12 12 48 chunk020_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 20 0 12 60 chunk020_00 h01
  exact h00
theorem chunk021_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 0 12 = some ⟨17504241110597074478825592612809426634,48365221443800188390999877062893629785⟩ := by decide +kernel
theorem chunk021_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 12 12 = some ⟨70165364955418285088656058004217254832,116561357945188776824824077342742830369⟩ := by decide +kernel
theorem chunk021_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 24 12 = some ⟨55444114308764157510031735279985260594,78707312669476813095894314935179865128⟩ := by decide +kernel
theorem chunk021_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 36 12 = some ⟨17914210278418314737814663542530042569,29881333598062665996344021615561459068⟩ := by decide +kernel
theorem chunk021_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 48 12 = some ⟨3181757152811589385061292298692057220,6539989814132645369003083444374615499⟩ := by decide +kernel
theorem chunk021_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 60 12 = some ⟨334517739333499233407910222062747401,854582905871451359255018686053782678⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk021_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 48 12 12 chunk021_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 36 12 24 chunk021_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 24 12 36 chunk021_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 12 12 48 chunk021_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 21 0 12 60 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
