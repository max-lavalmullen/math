import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 0 12 = some ⟨330015880113134312883825092196098779,1199621462783340903848225078211928291⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 12 12 = some ⟨2240218420999033241075408765176398874,5649223750565838023337690963042075184⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 24 12 = some ⟨3306463798883275072909072764876291452,9087066372185619910121765641783794394⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 36 12 = some ⟨2563912881678816029267862879024339659,8517157775668961770348261846708924303⟩ := by decide +kernel
theorem chunk014_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 48 12 = some ⟨1408081566436396325270606723025710812,5585299939941875842852536469548248365⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk014_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 36 12 12 chunk014_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 24 12 24 chunk014_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 12 12 36 chunk014_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 14 0 12 48 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 0 12 = some ⟨300194687453996388083518128334027296,1374126342419995673601756782684677306⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 12 12 = some ⟨2180452175032842688871423934303558158,6258165470915931848063002741134298532⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 24 12 = some ⟨2981205789688046618204002505854588664,9704309606157319668429620857163129799⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 36 12 = some ⟨2020703477741167979403905727855879980,8760724081908309064083840011300333467⟩ := by decide +kernel
theorem chunk015_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 48 12 = some ⟨990905432247864114205710134176809420,5548572464614120555366830859308458300⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk015_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 36 12 12 chunk015_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 24 12 24 chunk015_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 12 12 36 chunk015_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 15 0 12 48 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
