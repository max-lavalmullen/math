import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk068_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 0 12 = some ⟨-5017528674496226140524995964824488451,58088095244656395585529216599103844700⟩ := by decide +kernel
theorem chunk068_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 12 12 = some ⟨24876691584684166227479010654469463364,185937143640914003357505297882861266249⟩ := by decide +kernel
theorem chunk068_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 24 12 = some ⟨27426167248852778548586108760127403503,156319570760219955738231269259644878235⟩ := by decide +kernel
theorem chunk068_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 36 12 = some ⟨-30110853834221290667468259985858914778,27194762682226451952810631106149594959⟩ := by decide +kernel
theorem chunk068_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 48 12 = some ⟨-49702663565930036631861867296964305362,-21369610200886515690512695718869269896⟩ := by decide +kernel

theorem row068 : row 68 = some (R 68) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk068_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 36 12 12 chunk068_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 24 12 24 chunk068_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 12 12 36 chunk068_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 68 0 12 48 chunk068_00 h01
  exact h00
theorem chunk069_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 0 12 = some ⟨-2304871862029640446621746097931147321,62320750438259733712229635908544772978⟩ := by decide +kernel
theorem chunk069_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 12 12 = some ⟨35286783000092674691242092364554207003,202722169933594661091436223595935780705⟩ := by decide +kernel
theorem chunk069_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 24 12 = some ⟨40211476486651345188811117603829430711,177092558098966715182289335741979742812⟩ := by decide +kernel
theorem chunk069_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 36 12 = some ⟨-21144985082038068470978893649116150639,39161029675467591800554870776648135489⟩ := by decide +kernel
theorem chunk069_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 48 12 = some ⟨-48012185483029618139489726908447142289,-19260406989984765697446748739745984210⟩ := by decide +kernel

theorem row069 : row 69 = some (R 69) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk069_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 36 12 12 chunk069_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 24 12 24 chunk069_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 12 12 36 chunk069_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 69 0 12 48 chunk069_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
