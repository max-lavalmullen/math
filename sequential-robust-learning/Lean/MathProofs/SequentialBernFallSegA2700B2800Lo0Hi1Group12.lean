import MathProofs.SequentialBernFallSegA2700B2800Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 24 0 12 = some ⟨2382071069246881037338988529497977924,6002079918423238819262623623681431601⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 24 12 12 = some ⟨14030938314200051359413477961124029783,29164002862706841384543659002251613162⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 24 24 12 = some ⟨22181721842190513500863586974790037513,46852331513324112799344562045719250897⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk024_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 24 12 12 12 chunk024_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 24 0 12 24 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 25 0 12 = some ⟨1963287673339404700727854526446504631,5936809163442226037312712078783341931⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 25 12 12 = some ⟨11903722399076699031321178173538370298,27851540163759693750537006231293983728⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 25 24 12 = some ⟨18765868971016409407178069273415732634,43968022404600049643237367112914258098⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk025_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 25 12 12 12 chunk025_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 56 36 25 0 12 24 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2700B2800
