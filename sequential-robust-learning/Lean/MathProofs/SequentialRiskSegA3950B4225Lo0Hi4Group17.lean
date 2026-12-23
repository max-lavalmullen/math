import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 0 12 = some ⟨569262852045714193480288210249997027,3219637687749507800373275849705071040⟩ := by decide +kernel
theorem chunk034_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 12 12 = some ⟨3215901473240599893310445188454455423,14652984178314195454453984032383427001⟩ := by decide +kernel
theorem chunk034_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 24 12 = some ⟨2902059125886212459798327234733103136,13038085985067417398806932947758403368⟩ := by decide +kernel
theorem chunk034_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 36 12 = some ⟨630668418490918770518324317036798858,2600524475943242217182878672620588265⟩ := by decide +kernel
theorem chunk034_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 48 12 = some ⟨53620100677394681988283621122824079,182229825899688516291451424026681402⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk034_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 36 12 12 chunk034_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 24 12 24 chunk034_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 12 12 36 chunk034_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 34 0 12 48 chunk034_00 h01
  exact h00
theorem chunk035_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 0 12 = some ⟨397613412603619429233127731943101830,2392270380040360118110583424935048224⟩ := by decide +kernel
theorem chunk035_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 12 12 = some ⟨2439975016517039860367700745685706577,11937608368967188352688464412147466896⟩ := by decide +kernel
theorem chunk035_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 24 12 = some ⟨2309767738512284251130483969597513242,11266598090902440085256709113385058882⟩ := by decide +kernel
theorem chunk035_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 36 12 = some ⟨505609180971082523341338470633790208,2265116643725566807117165786239311656⟩ := by decide +kernel
theorem chunk035_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 48 12 = some ⟨42741991604481596632369853276410256,157111164693649865137100822110187070⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk035_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 36 12 12 chunk035_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 24 12 24 chunk035_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 12 12 36 chunk035_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 35 0 12 48 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
