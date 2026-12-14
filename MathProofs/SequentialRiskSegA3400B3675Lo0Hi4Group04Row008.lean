import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 0 12 = some ⟨241826473137150051689200313328707412,1058352833354364880961822191741736365⟩ := by decide +kernel
theorem chunk008_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 12 12 = some ⟨1832519450204700410934088550303052938,5592307968004092250253662822810117773⟩ := by decide +kernel
theorem chunk008_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 24 12 = some ⟨4101342697745790907877371074947773553,11393810892206485189602615028656887673⟩ := by decide +kernel
theorem chunk008_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 36 12 = some ⟨5607762003656017840418841881401930624,15005867631254304079414474527676778841⟩ := by decide +kernel
theorem chunk008_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 48 12 = some ⟨5671021427088937327464914101729695387,14919954786817633762220519777234660855⟩ := by decide +kernel
theorem chunk008_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 60 12 = some ⟨4625447488399517188663961700367937646,11914024653240809238376672387854646346⟩ := by decide +kernel
theorem chunk008_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 72 12 = some ⟨3103619325524870568301163736104787743,7919441375989138911710861183566200727⟩ := by decide +kernel
theorem chunk008_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 84 12 = some ⟨1772624161359958739168868283964826253,4478087867544159051461462224734405389⟩ := by decide +kernel
theorem chunk008_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 96 12 = some ⟨865760322551794074614615845504150364,2181516236566336832335988056130223568⟩ := by decide +kernel
theorem chunk008_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 108 12 = some ⟨365876552744696072945663130176232362,924236311918572440653244974944302568⟩ := by decide +kernel
theorem chunk008_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 120 12 = some ⟨135336083450210376573098078263717984,343373056412401474642477238951387139⟩ := by decide +kernel
theorem chunk008_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 132 12 = some ⟨43580940698290463060856671636959985,112327550404814979348954611183163640⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk008_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 120 12 12 chunk008_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 108 12 24 chunk008_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 96 12 36 chunk008_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 84 12 48 chunk008_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 72 12 60 chunk008_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 60 12 72 chunk008_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 48 12 84 chunk008_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 36 12 96 chunk008_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 24 12 108 chunk008_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 12 12 120 chunk008_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 8 0 12 132 chunk008_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
