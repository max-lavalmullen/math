import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk088_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 0 12 = some ⟨-287474523495256305173042487543036575738,-202360112585407127605418673184247337092⟩ := by decide +kernel
theorem chunk088_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 12 12 = some ⟨-370595713713770692088628984023981707616,-280996910104730626079710246901758663236⟩ := by decide +kernel
theorem chunk088_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 24 12 = some ⟨-386784477344870509597540601991342080986,-307643173441199149788603051127825816239⟩ := by decide +kernel
theorem chunk088_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 36 12 = some ⟨-337569422945433229030538893038697598820,-277028055340441668405127649489822505943⟩ := by decide +kernel

theorem row088 : row 88 = some (R 88) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk088_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 24 12 12 chunk088_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 12 12 24 chunk088_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 88 0 12 36 chunk088_00 h01
  exact h00
theorem chunk089_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 0 12 = some ⟨-279915979926153021786983706579040993290,-193857167575027866000336469816259588177⟩ := by decide +kernel
theorem chunk089_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 12 12 = some ⟨-367576724961742978355346195056845506844,-276868772695495619264350756106464131841⟩ := by decide +kernel
theorem chunk089_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 24 12 = some ⟨-388035972476081286304701776256983091100,-307644310262868177337333663796119426358⟩ := by decide +kernel
theorem chunk089_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 36 12 = some ⟨-341191298702059355773287130444616041994,-277776252879231354136054711887132085548⟩ := by decide +kernel

theorem row089 : row 89 = some (R 89) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk089_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 24 12 12 chunk089_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 12 12 24 chunk089_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 89 0 12 36 chunk089_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
