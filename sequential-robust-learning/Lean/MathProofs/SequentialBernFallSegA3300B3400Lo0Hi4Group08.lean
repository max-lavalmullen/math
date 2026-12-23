import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 0 12 = some ⟨4401595742559406633032422517803381765,14577600914964307587163460886614050910⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 12 12 = some ⟨14698087623347750708610607590218495202,39908403146765706782160778065887195061⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 24 12 = some ⟨12090836212465354586360777628912579959,30049394789544543258372555682231305163⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 36 12 = some ⟨5593793479055893555309686072498790187,13012392581451314699757709629185600022⟩ := by decide +kernel
theorem chunk016_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 48 12 = some ⟨1374156275169881520600742917014425393,3381404078922064985020497513173866163⟩ := by decide +kernel
theorem chunk016_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 60 12 = some ⟨184549316117108377825186404215394171,515855652554821375927774452869214951⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk016_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 48 12 12 chunk016_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 36 12 24 chunk016_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 24 12 36 chunk016_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 12 12 48 chunk016_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 16 0 12 60 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 0 12 = some ⟨3032811868720058181350666630491154627,14067341895559978555821781085838675624⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 12 12 = some ⟨11739405565831607302624525129044021371,37089369707528415522713858181669819775⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 24 12 = some ⟨11153164087316982878560097012981657870,28266328627739299440512330435515225176⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 36 12 = some ⟨5596215133070873555070908311399335448,12876142402894753090809995615096751479⟩ := by decide +kernel
theorem chunk017_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 48 12 = some ⟨1407741690460079550177414426665017072,3443327790537398533509885757131300178⟩ := by decide +kernel
theorem chunk017_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 60 12 = some ⟨188420431162057313443128557264461764,526797876268464276380180164360205707⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk017_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 48 12 12 chunk017_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 36 12 24 chunk017_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 24 12 36 chunk017_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 12 12 48 chunk017_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 17 0 12 60 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
