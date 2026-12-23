import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 0 12 = some ⟨-51952805305006711448091245044426879633,-16682417334590256486540638548377037437⟩ := by decide +kernel
theorem chunk038_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 12 12 = some ⟨-117402893174277777677167223103662427091,-54362757461033387862060084526845176147⟩ := by decide +kernel
theorem chunk038_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 24 12 = some ⟨-60796056677353649553291596834065787031,-27024810852718319972848609583284503753⟩ := by decide +kernel
theorem chunk038_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 36 12 = some ⟨-8358270704905952218831378632535414014,-2745761578371698428066273452362100339⟩ := by decide +kernel
theorem chunk038_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 48 12 = some ⟨61411092289428633891497967638917069,620828763240853787674100227651844432⟩ := by decide +kernel
theorem chunk038_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 60 12 = some ⟨49044069248066423950804597372079103,159300791396519638221311660788934826⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk038_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 48 12 12 chunk038_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 36 12 24 chunk038_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 24 12 36 chunk038_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 12 12 48 chunk038_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 38 0 12 60 chunk038_00 h01
  exact h00
theorem chunk039_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 0 12 = some ⟨-50373379745463880006693536812628701753,-16478888888868610447398275408263616711⟩ := by decide +kernel
theorem chunk039_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 12 12 = some ⟨-117668795672007421031114538669215567886,-54436098215565406551828290438715140605⟩ := by decide +kernel
theorem chunk039_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 24 12 = some ⟨-63782564479792889588735602745448449538,-28199334942625619130487248764521272278⟩ := by decide +kernel
theorem chunk039_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 36 12 = some ⟨-9366547342198275358077129995276842266,-3219362130695335816072245091452708303⟩ := by decide +kernel
theorem chunk039_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 48 12 = some ⟨-42763398010118449838743776431787656,458462723974176375548097618634937948⟩ := by decide +kernel
theorem chunk039_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 60 12 = some ⟨42228500983676815089147673402277899,139879590010738020625728658444989222⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk039_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 48 12 12 chunk039_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 36 12 24 chunk039_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 24 12 36 chunk039_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 12 12 48 chunk039_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 39 0 12 60 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
