import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 0 12 = some ⟨-53564181635133849469332730817588753138,-16409372794952898897312429662663405567⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 12 12 = some ⟨-114198514924694917922691189262857072859,-52597777346643782852422783741451459621⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 24 12 = some ⟨-53951025856751210162719419684727468052,-24008622556230041330119469241375554989⟩ := by decide +kernel
theorem chunk036_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 36 12 = some ⟨-6222395789912785228157017209564244359,-1592899689997404298151771522166252457⟩ := by decide +kernel
theorem chunk036_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 48 12 = some ⟨243920618425017898512596426637766599,968690449001365076327944061013936469⟩ := by decide +kernel
theorem chunk036_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 60 12 = some ⟨63591856215513837218672838735517938,201395595510734231719810509916598897⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk036_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 48 12 12 chunk036_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 36 12 24 chunk036_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 24 12 36 chunk036_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 12 12 48 chunk036_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 36 0 12 60 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 0 12 = some ⟨-52937221979666045192585287534708905023,-16655155982666797019472687143617597488⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 12 12 = some ⟨-116104053626490515319242000754300049017,-53715738769144776283033198485887258166⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 24 12 = some ⟨-57476364231774834338600013210349040388,-25586207085942780194731708683089642777⟩ := by decide +kernel
theorem chunk037_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 36 12 = some ⟨-7293870534709107390749206740879228124,-2193231380792533707220917865763743597⟩ := by decide +kernel
theorem chunk037_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 48 12 = some ⟨158455168078969715664561743139793307,789936087813944232389167639321787082⟩ := by decide +kernel
theorem chunk037_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 60 12 = some ⟨56031300764437011417462529457601354,179435478473119087609825112337940844⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk037_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 48 12 12 chunk037_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 36 12 24 chunk037_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 24 12 36 chunk037_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 12 12 48 chunk037_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 37 0 12 60 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
