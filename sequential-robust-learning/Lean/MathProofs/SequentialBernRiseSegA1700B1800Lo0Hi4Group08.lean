import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 0 12 = some ⟨-32918429538359658777774394835717537636,-11535375059294492063853449206970137630⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 12 12 = some ⟨-110708293121740621748205301660005008888,-44697461054918272210395591584596547471⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 24 12 = some ⟨-95502052166295230989360677959256348813,-33898983098999974199518588597933083640⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 36 12 = some ⟨-38294024874924984572774470468793724664,-11878777255578545616936720824123921403⟩ := by decide +kernel
theorem chunk016_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 48 12 = some ⟨-8791525847247294416799866843935393633,-2406052175892734206406072046359588239⟩ := by decide +kernel
theorem chunk016_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 60 12 = some ⟨-1262472496361300127173069285890619533,-305587162228979097019680269319480603⟩ := by decide +kernel
theorem chunk016_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 72 12 = some ⟨-119834435400423711001360918748317556,-25593864880166152855961556448826564⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk016_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 60 12 12 chunk016_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 48 12 24 chunk016_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 36 12 36 chunk016_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 24 12 48 chunk016_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 12 12 60 chunk016_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 16 0 12 72 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 0 12 = some ⟨-35893198267376911096395712902484801988,-13024283069532678607991430440288782302⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 12 12 = some ⟨-118267732192366784152006717781923090472,-48154576259721731930348228124974582224⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 24 12 = some ⟨-98731627030067990773817631347706827289,-35496983624780160202647645650126978718⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 36 12 = some ⟨-38579095968897641181621256887413124790,-12109249649255823015440964300161678569⟩ := by decide +kernel
theorem chunk017_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 48 12 = some ⟨-8578374783400376827973412032193107144,-2387052797351531198650989030931062041⟩ := by decide +kernel
theorem chunk017_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 60 12 = some ⟨-1188292912379389165654926137762189773,-292402454430518840207775676811578205⟩ := by decide +kernel
theorem chunk017_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 72 12 = some ⟨-108663936862070285083840273388465713,-23426891810588107861875001400923840⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk017_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 60 12 12 chunk017_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 48 12 24 chunk017_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 36 12 36 chunk017_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 24 12 48 chunk017_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 12 12 60 chunk017_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 17 0 12 72 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
