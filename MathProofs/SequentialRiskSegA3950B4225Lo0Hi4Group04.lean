import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 0 12 = some ⟨10285905381769643636163532944147290484,36115377515575563996815067027993165601⟩ := by decide +kernel
theorem chunk008_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 12 12 = some ⟨37416148247028140841195409900639382807,82263309039145996678321775399077258065⟩ := by decide +kernel
theorem chunk008_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 24 12 = some ⟨20953187504593303719246183931939858369,45823963895553893105743209593730173405⟩ := by decide +kernel
theorem chunk008_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 36 12 = some ⟨4215043966468877237601949769499664084,10914614160920143032021172069292927930⟩ := by decide +kernel
theorem chunk008_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 48 12 = some ⟨385266667208750840333319317464569749,1281756562650248644996860189860999390⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk008_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 36 12 12 chunk008_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 24 12 24 chunk008_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 12 12 36 chunk008_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 8 0 12 48 chunk008_00 h01
  exact h00
theorem chunk009_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 0 12 = some ⟨13168523477607584487883486574342036739,43394385945092507482744017316488121398⟩ := by decide +kernel
theorem chunk009_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 12 12 = some ⟨46486000752753422600972445176161756212,92846751809197221324014060644948773796⟩ := by decide +kernel
theorem chunk009_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 24 12 = some ⟨24818587966186990134438149321401043786,50384953726559549392066036088325671356⟩ := by decide +kernel
theorem chunk009_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 36 12 = some ⟨4818255203052660412469475964442458691,11994779273023884188870352953394318150⟩ := by decide +kernel
theorem chunk009_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 48 12 = some ⟨428635649384002152291406900342031221,1406227408435116900847696450300742862⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk009_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 36 12 12 chunk009_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 24 12 24 chunk009_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 12 12 36 chunk009_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 9 0 12 48 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
