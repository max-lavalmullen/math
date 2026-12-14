import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 0 12 = some ⟨1109400813142386045662023126405311057,5618763628392948380485016471896355879⟩ := by decide +kernel
theorem chunk032_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 12 12 = some ⟨5383974952847633644758275233778822496,21559004407907887453084685942440274291⟩ := by decide +kernel
theorem chunk032_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 24 12 = some ⟨4424356311133171391756474937969135375,17280409874724299728019503406649390411⟩ := by decide +kernel
theorem chunk032_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 36 12 = some ⟨952507929101890077771338564338255467,3406289332301707653183701470840930028⟩ := by decide +kernel
theorem chunk032_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 48 12 = some ⟨81639487799837816168271682446460049,245978788283123117984129939506144700⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk032_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 36 12 12 chunk032_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 24 12 24 chunk032_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 12 12 36 chunk032_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 32 0 12 48 chunk032_00 h01
  exact h00
theorem chunk033_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 0 12 = some ⟨800878372473091506237623926133322876,4277080943360027482897594633564715767⟩ := by decide +kernel
theorem chunk033_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 12 12 = some ⟨4177383123303960241002874802606534300,17870018385862125554652720360176086895⟩ := by decide +kernel
theorem chunk033_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 24 12 = some ⟨3584104822405170769975123598310847874,15066304451188495942947168103862559481⟩ := by decide +kernel
theorem chunk033_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 36 12 = some ⟨775527714592536287407137923908993770,2983857288215827824233954162869402305⟩ := by decide +kernel
theorem chunk033_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 48 12 = some ⟨66153401809077347023690981983554144,212008164319515024619736140572363338⟩ := by decide +kernel

theorem row033 : row 33 = some (R 33) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk033_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 36 12 12 chunk033_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 24 12 24 chunk033_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 12 12 36 chunk033_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 33 0 12 48 chunk033_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
