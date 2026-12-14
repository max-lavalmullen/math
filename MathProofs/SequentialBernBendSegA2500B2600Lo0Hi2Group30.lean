import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 0 12 = some ⟨-26549461132463698919647667523434992369,22424449396480017523536940962695168039⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 12 12 = some ⟨-72050229092555880508242883156956439988,53969373809792158421082894091277918124⟩ := by decide +kernel
theorem chunk060_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 24 12 = some ⟨-79845816527231165085755637997091086590,13574698771568048150986187354783701070⟩ := by decide +kernel
theorem chunk060_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 36 12 = some ⟨-81936242934359382241148852574157300151,-31187052988036705944774643803906484570⟩ := by decide +kernel
theorem chunk060_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 48 12 = some ⟨-51887376756020674351229845795543840413,-29826701411994429158887534019647717220⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk060_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 36 12 12 chunk060_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 24 12 24 chunk060_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 12 12 36 chunk060_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 60 0 12 48 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 0 12 = some ⟨-24531080751144697148994301379612766792,26841567274069634940639439907132298020⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 12 12 = some ⟨-60856381807638165955008328132098777680,69062165107278321389949110632816362830⟩ := by decide +kernel
theorem chunk061_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 24 12 = some ⟨-67503257148513536888061161139126684575,27866510435895752451784300169003208206⟩ := by decide +kernel
theorem chunk061_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 36 12 = some ⟨-77719830049159707085098597026279628432,-26956903086848454991012994372005765995⟩ := by decide +kernel
theorem chunk061_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 48 12 = some ⟨-52261020283338588105501570359757330348,-29501081953666339595740530127741802775⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk061_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 36 12 12 chunk061_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 24 12 24 chunk061_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 12 12 36 chunk061_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 61 0 12 48 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
