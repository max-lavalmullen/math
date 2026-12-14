import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk090_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 0 12 = some ⟨-278376392474473305812085087172509046377,-191724334922060556959923299362033777752⟩ := by decide +kernel
theorem chunk090_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 12 12 = some ⟨-371529528330793449697293609126724971456,-278731581484474867012816032254371006646⟩ := by decide +kernel
theorem chunk090_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 24 12 = some ⟨-395489580054376137634989456010716692213,-313306537456766894343917722480090324858⟩ := by decide +kernel
theorem chunk090_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 36 12 = some ⟨-346996912127725458642903510083217347239,-282051254955306068125131397034467337093⟩ := by decide +kernel

theorem row090 : row 90 = some (R 90) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk090_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 24 12 12 chunk090_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 12 12 24 chunk090_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 90 0 12 36 chunk090_00 h01
  exact h00
theorem chunk091_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 0 12 = some ⟨-268026501769165510741159524531687164705,-180959522559125708156320746757366994750⟩ := by decide +kernel
theorem chunk091_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 12 12 = some ⟨-366126473186973643297837690664485678728,-273030213168174355131425300201550873408⟩ := by decide +kernel
theorem chunk091_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 24 12 = some ⟨-395498670764895931295083807477289691216,-312043998311688704147124896478819638256⟩ := by decide +kernel
theorem chunk091_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 36 12 = some ⟨-347906567704538508461277507104411207726,-283863058090051894426093085049724945017⟩ := by decide +kernel

theorem row091 : row 91 = some (R 91) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk091_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 24 12 12 chunk091_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 12 12 24 chunk091_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 91 0 12 36 chunk091_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
