import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 0 12 = some ⟨-43754744626140983187482572859981940358,-14791248946684522744993623124107539573⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 12 12 = some ⟨-114287955693085623872632972159500817576,-51850517225697928134320787339512486381⟩ := by decide +kernel
theorem chunk042_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 24 12 = some ⟨-71374766185267754012138542096371198837,-30493584947143179735565387260128835783⟩ := by decide +kernel
theorem chunk042_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 36 12 = some ⟨-12181849614256256762596417599143329078,-4367501201499178938803213359739540646⟩ := by decide +kernel
theorem chunk042_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 48 12 = some ⟨-375725075495793098828755594589744762,87188246603232101682598455952862442⟩ := by decide +kernel
theorem chunk042_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 60 12 = some ⟨24412508324940472597793824403633569,90479365387221495867418629836439755⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk042_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 48 12 12 chunk042_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 36 12 24 chunk042_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 24 12 36 chunk042_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 12 12 48 chunk042_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 42 0 12 60 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 0 12 = some ⟨-41092360571251027811110681099290196013,-13957632347153448964201560731776878887⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 12 12 = some ⟨-111847796148082642062263718728497545331,-50292158506711684972458606083036645504⟩ := by decide +kernel
theorem chunk043_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 24 12 = some ⟨-73250469754443873024715331046283783485,-30867018641298061640885273514682166796⟩ := by decide +kernel
theorem chunk043_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 36 12 = some ⟨-13064039707188721225291817033609027891,-4656886598682012089876570085162519424⟩ := by decide +kernel
theorem chunk043_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 48 12 = some ⟨-484091968177728331747560268506703626,1795415979061051447763208929361757⟩ := by decide +kernel
theorem chunk043_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 60 12 = some ⟨19428582843855952363404784632524717,76468410906293807773367444739140121⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk043_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 48 12 12 chunk043_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 36 12 24 chunk043_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 24 12 36 chunk043_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 12 12 48 chunk043_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 43 0 12 60 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
