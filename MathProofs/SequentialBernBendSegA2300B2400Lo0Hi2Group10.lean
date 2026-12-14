import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 0 12 = some ⟨-49169965296576878829531841863669241038,-5071944109348456320368582239377568753⟩ := by decide +kernel
theorem chunk020_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 12 12 = some ⟨-161092928351842599307121464248559329325,-38501988258535815227733115393520255889⟩ := by decide +kernel
theorem chunk020_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 24 12 = some ⟨-126027013120536567374676076189984237102,-43298513978225696450169025111991166795⟩ := by decide +kernel
theorem chunk020_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 36 12 = some ⟨-46964961460262096120429732283239408180,-15996525790133479843248572783594833184⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk020_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 24 12 12 chunk020_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 12 12 24 chunk020_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 20 0 12 36 chunk020_00 h01
  exact h00
theorem chunk021_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 0 12 = some ⟨-56590044268583097201658419001454224649,-6896754584672916516253170794174028098⟩ := by decide +kernel
theorem chunk021_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 12 12 = some ⟨-181086713367577725400440927471864982632,-45345600286127169975082995219573730104⟩ := by decide +kernel
theorem chunk021_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 24 12 = some ⟨-137224982668297322336812136826151108344,-49404601580351961696526926547434562034⟩ := by decide +kernel
theorem chunk021_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 36 12 = some ⟨-50084080514890105824159393874288879479,-18507200954955398948793852854585822149⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk021_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 24 12 12 chunk021_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 12 12 24 chunk021_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 21 0 12 36 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
