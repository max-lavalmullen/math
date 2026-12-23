import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 0 12 = some ⟨-6982742687927743382915951987108891261,1103706173656600411157443898160858687⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 12 12 = some ⟨-30755214747847397404751909867368965050,-3401092694841228669130647046197619125⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 24 12 = some ⟨-45524636174694736246702068997087128784,-11520789672011096349979963429370201520⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 36 12 = some ⟨-35539720980478440901966720792417103625,-10848455627652977068509141488795009295⟩ := by decide +kernel
theorem chunk028_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 48 12 = some ⟨-16097560882569178396079020073996507502,-4520621491299759705702468107842049532⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk028_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 36 12 12 chunk028_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 24 12 24 chunk028_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 12 12 36 chunk028_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 28 0 12 48 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 0 12 = some ⟨-8283911570171115878559423859732197112,708131464718446870423007189882642617⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 12 12 = some ⟨-36494543590286091836094108650813771316,-5781143824285618898044287918159074604⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 24 12 = some ⟨-52353721686346712763635704810333764377,-15197264504017820171249797878730979354⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 36 12 = some ⟨-39626992648772456108277843587464802804,-13460672068174616447067382926028017015⟩ := by decide +kernel
theorem chunk029_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 48 12 = some ⟨-17600659337304610505946282823237945227,-5508342429675967544068368468212067260⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk029_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 36 12 12 chunk029_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 24 12 24 chunk029_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 12 12 36 chunk029_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 29 0 12 48 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
