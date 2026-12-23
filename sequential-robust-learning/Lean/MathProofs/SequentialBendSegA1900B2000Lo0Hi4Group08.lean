import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 0 12 = some ⟨-46533210300213157891258184679051670968,14065467772346248058515248180117981593⟩ := by decide +kernel
theorem chunk016_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 12 12 = some ⟨-110977038366209659358634016542974414853,-2827303789893052748231190635569873478⟩ := by decide +kernel
theorem chunk016_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 24 12 = some ⟨-64245327743698854089637759372229688614,8895415804021351810722598629038854798⟩ := by decide +kernel
theorem chunk016_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 36 12 = some ⟨-12774403495003736386064631412387919674,8751679536936242575242446082336374945⟩ := by decide +kernel
theorem chunk016_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 48 12 = some ⟨-1002763109757099137549836234528324817,2153826546254073968115653308546471402⟩ := by decide +kernel
theorem chunk016_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 60 12 = some ⟨-21556134868766381844261559562145053,239877052718930165272956464712113284⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk016_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 48 12 12 chunk016_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 36 12 24 chunk016_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 24 12 36 chunk016_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 12 12 48 chunk016_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 16 0 12 60 chunk016_00 h01
  exact h00
theorem chunk017_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 0 12 = some ⟨-61402153566984750379244765559356155039,11971165616164811395034262738247705678⟩ := by decide +kernel
theorem chunk017_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 12 12 = some ⟨-142377441228750439505884352424027472479,-15377110949192947156735163382399815865⟩ := by decide +kernel
theorem chunk017_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 24 12 = some ⟨-72988497193400477615693184110748979545,3377398220984757019866627032404027160⟩ := by decide +kernel
theorem chunk017_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 36 12 = some ⟨-12718350801114460196015271198208331651,7661943155802657508075127532232693389⟩ := by decide +kernel
theorem chunk017_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 48 12 = some ⟨-839974857961548067948336569644662145,2028620988574086552269403731221070369⟩ := by decide +kernel
theorem chunk017_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 60 12 = some ⟨-7999255813519254889018754335480565,223876713553266857422137350710156471⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk017_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 48 12 12 chunk017_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 36 12 24 chunk017_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 24 12 36 chunk017_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 12 12 48 chunk017_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 17 0 12 60 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
