import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 0 12 = some ⟨4047245830924980291327887547620924671,8804977568284792554783265934368466190⟩ := by decide +kernel
theorem chunk022_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 12 12 = some ⟨17824944833236291058738819710476385320,34595900937791710678987248286453084822⟩ := by decide +kernel
theorem chunk022_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 24 12 = some ⟨20407581558854626929113486270872506704,39885629355829671173823222050202612316⟩ := by decide +kernel
theorem chunk022_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 36 12 = some ⟨13995894647492327451687579968086920016,27326075455180922271757193186014872034⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk022_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 24 12 12 chunk022_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 12 12 24 chunk022_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 22 0 12 36 chunk022_00 h01
  exact h00
theorem chunk023_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 0 12 = some ⟨4107923886054237582429389886092983254,9021982433524124017820801083920503485⟩ := by decide +kernel
theorem chunk023_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 12 12 = some ⟨17551008042250159935868882700389109399,34892625628114804924581360876590101641⟩ := by decide +kernel
theorem chunk023_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 24 12 = some ⟨19905823310804222398844167666611243618,39416171466448737526080085330599253034⟩ := by decide +kernel
theorem chunk023_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 36 12 = some ⟨13882117292601861280194329246964400217,27047258439294404923698143870313813181⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk023_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 24 12 12 chunk023_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 12 12 24 chunk023_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 23 0 12 36 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
