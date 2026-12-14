import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 0 12 = some ⟨447123824970901702257251972406961178,1799183052039326975735690049193698611⟩ := by decide +kernel
theorem chunk004_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 12 12 = some ⟨2078859982542589755550310495332413258,7823464742710067886684351233685260511⟩ := by decide +kernel
theorem chunk004_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 24 12 = some ⟨1731061855094185776990381126305579882,9417387885866413142857389147971087318⟩ := by decide +kernel
theorem chunk004_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 36 12 = some ⟨481923770866362808259179022244910998,5183560826189929687693671308435215658⟩ := by decide +kernel
theorem chunk004_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 48 12 = some ⟨34818898726046350859900541417964578,1514772077442263722617204480021439433⟩ := by decide +kernel
theorem chunk004_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 60 12 = some ⟨-29945345305473763192299709912473851,248915298739809679946747432969495306⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk004_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 48 12 12 chunk004_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 36 12 24 chunk004_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 24 12 36 chunk004_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 12 12 48 chunk004_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 4 0 12 60 chunk004_00 h01
  exact h00
theorem chunk005_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 0 12 = some ⟨745988593763688110437618650038998770,3010697738729210954473572732808767725⟩ := by decide +kernel
theorem chunk005_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 12 12 = some ⟨3409148046057231955454317551192976937,12681956126582693928035341790267244177⟩ := by decide +kernel
theorem chunk005_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 24 12 = some ⟨2485311912617766216506527272303561222,14767668951265666666640338582417182781⟩ := by decide +kernel
theorem chunk005_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 36 12 = some ⟨497497405967331168777238753071842108,7665359038096659149006303861476564002⟩ := by decide +kernel
theorem chunk005_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 48 12 = some ⟨-169182454026332163973608574557581555,2064221350349056107974569380479218113⟩ := by decide +kernel
theorem chunk005_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 60 12 = some ⟨-83222819023955388294479984504367745,310412778506300666824118232771705056⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk005_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 48 12 12 chunk005_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 36 12 24 chunk005_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 24 12 36 chunk005_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 12 12 48 chunk005_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 5 0 12 60 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
