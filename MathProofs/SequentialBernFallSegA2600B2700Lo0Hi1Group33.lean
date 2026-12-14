import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 0 12 = some ⟨-15655099031831502498414999976943368176,-4307508584698007789206844115109187839⟩ := by decide +kernel
theorem chunk066_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 12 12 = some ⟨-76688305443626533045955265274846780369,-33612067466318423517895725970233355073⟩ := by decide +kernel
theorem chunk066_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 24 12 = some ⟨-138220880788807880074401840954387697495,-73359909319348974384756403778239939810⟩ := by decide +kernel
theorem chunk066_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 36 12 = some ⟨-160322785481965166124349669594988121608,-93570039420930593892677262335326381627⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk066_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 24 12 12 chunk066_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 12 12 24 chunk066_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 66 0 12 36 chunk066_00 h01
  exact h00
theorem chunk067_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 0 12 = some ⟨-16116910963570592925302930174662206318,-4587688687557526200891336081254747371⟩ := by decide +kernel
theorem chunk067_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 12 12 = some ⟨-79240730063450225904597558235963218301,-35300079383918985604688931929538075287⟩ := by decide +kernel
theorem chunk067_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 24 12 = some ⟨-142982994513809111439359925004653444804,-76864200129837130987836672886994839927⟩ := by decide +kernel
theorem chunk067_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 36 12 = some ⟨-166598363239366592251645246093390317119,-97968408463050991738995519115813752346⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk067_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 24 12 12 chunk067_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 12 12 24 chunk067_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 67 0 12 36 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
