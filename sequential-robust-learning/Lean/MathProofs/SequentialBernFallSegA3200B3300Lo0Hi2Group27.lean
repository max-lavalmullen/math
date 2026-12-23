import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 0 12 = some ⟨-36474741416354176264719578043593871249,-11716071445878818921351810059510203694⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 12 12 = some ⟨-108895837031644835987228080574795683899,-55554296862808949143659592823886439121⟩ := by decide +kernel
theorem chunk054_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 24 12 = some ⟨-95340453315043256595051197180678866694,-53270372220905776992670418307566436893⟩ := by decide +kernel
theorem chunk054_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 36 12 = some ⟨-38066524350440627931531609631777851496,-19940413960131018000196928835625576024⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk054_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 24 12 12 chunk054_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 12 12 24 chunk054_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 54 0 12 36 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 0 12 = some ⟨-36561462926914199714898456971503327481,-12059981223891085379801503353919022910⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 12 12 = some ⟨-110109655923976446255084604252162006548,-56712453229390391320677370114231296947⟩ := by decide +kernel
theorem chunk055_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 24 12 = some ⟨-98301984744069497104992530317351898500,-55169858221794591534487747137868387181⟩ := by decide +kernel
theorem chunk055_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 36 12 = some ⟨-40332396804872409948921119968255618542,-21289440761238400716937139776979083816⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk055_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 24 12 12 chunk055_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 12 12 24 chunk055_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 55 0 12 36 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
