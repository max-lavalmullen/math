import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 0 12 = some ⟨-26357406499474806100429528006634386014,-6463616725811478311597606238944929846⟩ := by decide +kernel
theorem chunk070_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 12 12 = some ⟨-102466643470783978618709590158134468840,-38552697885039333212747396850570354462⟩ := by decide +kernel
theorem chunk070_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 24 12 = some ⟨-152749417736696937473762179058667650102,-65280196333818275401310370046266180221⟩ := by decide +kernel
theorem chunk070_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 36 12 = some ⟨-135108235519631796854058229798556372646,-58514278174567234253686628664767893664⟩ := by decide +kernel
theorem chunk070_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 48 12 = some ⟨-69424941490590788717130279505570235085,-29020085824389330257115906094391021218⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk070_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 36 12 12 chunk070_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 24 12 24 chunk070_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 12 12 36 chunk070_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 70 0 12 48 chunk070_00 h01
  exact h00
theorem chunk071_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 0 12 = some ⟨-25270167813252608172630697749042592371,-6167921014406593790918152079526781230⟩ := by decide +kernel
theorem chunk071_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 12 12 = some ⟨-99060480744976996925024615736019304999,-36900247419773566356551174091510748817⟩ := by decide +kernel
theorem chunk071_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 24 12 = some ⟨-150816685842598747284137116315831367398,-63764825319623083255003104478932051252⟩ := by decide +kernel
theorem chunk071_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 36 12 = some ⟨-136442425137009156419552462610949654729,-58318774379347455509941645614948713530⟩ := by decide +kernel
theorem chunk071_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 48 12 = some ⟨-71316975166894572594709713147853390648,-29511356370185876747945687974705768338⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk071_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 36 12 12 chunk071_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 24 12 24 chunk071_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 12 12 36 chunk071_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 71 0 12 48 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
