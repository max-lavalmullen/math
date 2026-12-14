import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk036_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 0 12 = some ⟨-5874171581065121161378432581523703977,4263314834248294449098837017079345299⟩ := by decide +kernel
theorem chunk036_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 12 12 = some ⟨-20122943556120956775816678750510002728,11266670088894179191426264169365262377⟩ := by decide +kernel
theorem chunk036_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 24 12 = some ⟨-20826294490299469251469528315480900821,10752558447434126555525531890213564145⟩ := by decide +kernel
theorem chunk036_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 36 12 = some ⟨-5462511447325425459629470030499375902,12843939697167596918881440062943078689⟩ := by decide +kernel
theorem chunk036_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 48 12 = some ⟨4841122820155380649590346086451716633,14985425278233486868484903452558075413⟩ := by decide +kernel

theorem row036 : row 36 = some (R 36) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk036_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 36 12 12 chunk036_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 24 12 24 chunk036_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 12 12 36 chunk036_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 36 0 12 48 chunk036_00 h01
  exact h00
theorem chunk037_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 0 12 = some ⟨-7285673536830213718251469011052146150,3627585802917474861305501343217338200⟩ := by decide +kernel
theorem chunk037_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 12 12 = some ⟨-25782620899843211405165489123064408685,7681773730258365089551057705717870934⟩ := by decide +kernel
theorem chunk037_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 24 12 = some ⟨-26930239432734697812652034340397020350,5970566926239102357205131772603209816⟩ := by decide +kernel
theorem chunk037_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 36 12 = some ⟨-9128702271586234880370194507828938435,9457896393021012514054265515766865146⟩ := by decide +kernel
theorem chunk037_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 48 12 = some ⟨3614468678158681306333596040343317789,13365318547467202821849553660223242355⟩ := by decide +kernel

theorem row037 : row 37 = some (R 37) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk037_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 36 12 12 chunk037_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 24 12 24 chunk037_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 12 12 36 chunk037_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 37 0 12 48 chunk037_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
