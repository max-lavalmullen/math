import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 0 12 = some ⟨-40460198959553709704923124185511125891,-8800206542294253719215387822230738602⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 12 12 = some ⟨-125139350394347967961133610368940964732,-38215306893595218444091415998872732048⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 24 12 = some ⟨-96064006303246868303151326500668898924,-32168498273833107214738781156203683324⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 36 12 = some ⟨-36487214109191854332030699539073371066,-11808692548117665914998067467151173268⟩ := by decide +kernel
theorem chunk022_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 48 12 = some ⟨-7453043911647609743999502807695715316,-2189849304744455364938596101377664778⟩ := by decide +kernel
theorem chunk022_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 60 12 = some ⟨-888784037103849062999105910466654340,-228278486819646578858199431506600680⟩ := by decide +kernel
theorem chunk022_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 72 12 = some ⟨-67120786014642783627535553059815235,-14950622825412549178716410752500176⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk022_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 60 12 12 chunk022_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 48 12 24 chunk022_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 36 12 36 chunk022_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 24 12 48 chunk022_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 12 12 60 chunk022_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 22 0 12 72 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 0 12 = some ⟨-39234800515498307785296673705997983599,-3881318958708073997779692104902455366⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 12 12 = some ⟨-117139259314228620816035687853549060636,-25651240341136836004264293635990049755⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 24 12 = some ⟨-91567740437193352251066482980604290330,-28816333657290001313033992372898136791⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 36 12 = some ⟨-35747009254869470805580573519030430062,-11520026693471162734692030503373516261⟩ := by decide +kernel
theorem chunk023_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 48 12 = some ⟨-7291081552596277366854747218162534979,-2151794621386906750626430790101377877⟩ := by decide +kernel
theorem chunk023_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 60 12 = some ⟨-847313078566657602730267662571421168,-218379276196784733307344691192710046⟩ := by decide +kernel
theorem chunk023_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 72 12 = some ⟨-61781868557932585169556158738795780,-13716566807754294572994822116683404⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk023_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 60 12 12 chunk023_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 48 12 24 chunk023_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 36 12 36 chunk023_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 24 12 48 chunk023_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 12 12 60 chunk023_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 23 0 12 72 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
