import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 0 12 = some ⟨-36126575550357085497445424180715627648,-12409576389722472367807575068561663436⟩ := by decide +kernel
theorem chunk058_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 12 12 = some ⟨-111787492099332595995132558200683850469,-58099322367519848668230594938220725328⟩ := by decide +kernel
theorem chunk058_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 24 12 = some ⟨-106483893651786130368360574306064616415,-59224513347008240268036442434981174549⟩ := by decide +kernel
theorem chunk058_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 36 12 = some ⟨-47095562769136526036218451756960717375,-24793379236465851356084279207165241190⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk058_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 24 12 12 chunk058_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 12 12 24 chunk058_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 58 0 12 36 chunk058_00 h01
  exact h00
theorem chunk059_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 0 12 = some ⟨-35605546202550855760565330911362067847,-12373086466253996279086356693889424318⟩ := by decide +kernel
theorem chunk059_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 12 12 = some ⟨-111371538099703662232759199569959885625,-58043294791022299345293007109368452335⟩ := by decide +kernel
theorem chunk059_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 24 12 = some ⟨-108269100022393592156986682826444913427,-60185912792211685029072147253412587452⟩ := by decide +kernel
theorem chunk059_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 36 12 = some ⟨-48983738876233189846269341623399459411,-25802515618097320878901223560718323526⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk059_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 24 12 12 chunk059_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 12 12 24 chunk059_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 59 0 12 36 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
