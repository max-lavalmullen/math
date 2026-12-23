import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 0 12 = some ⟨-316105590498200052587410022451500260000,26146823631072622882611717588192343025⟩ := by decide +kernel
theorem chunk018_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 12 12 = some ⟨-309496237638982203117912384881074411937,-51682240229272044961380569869874002717⟩ := by decide +kernel
theorem chunk018_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 24 12 = some ⟨-24928932779846716117544390289847837236,-2753535753636320905170957652346147187⟩ := by decide +kernel
theorem chunk018_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 36 12 = some ⟨-235561923279850330125953497253537757,-13083326799338635242293078862120668⟩ := by decide +kernel
theorem chunk018_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 48 12 = some ⟨-545217748311215621984107738246994,-14800382897335560663776399122913⟩ := by decide +kernel
theorem chunk018_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 60 12 = some ⟨-418308381746150730387653951908,-5400479608998551929282132805⟩ := by decide +kernel
theorem chunk018_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 72 12 = some ⟨-112741653634911785085816571,-588953416927476465516117⟩ := by decide +kernel
theorem chunk018_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 84 12 = some ⟨-10905211282101175191412,-20482823239312379835⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk018_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 72 12 12 chunk018_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 60 12 24 chunk018_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 48 12 36 chunk018_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 36 12 48 chunk018_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 24 12 60 chunk018_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 12 12 72 chunk018_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 18 0 12 84 chunk018_00 h01
  exact h00
theorem chunk019_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 0 12 = some ⟨-348628303236861924868084135009182393046,53403081942572485842750639705440883919⟩ := by decide +kernel
theorem chunk019_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 12 12 = some ⟨-327241105597959132943455024637510126838,-51614865345314185125085614464268242788⟩ := by decide +kernel
theorem chunk019_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 24 12 = some ⟨-25950246190028310101200072016220783280,-3036589086104931374066981572356512017⟩ := by decide +kernel
theorem chunk019_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 36 12 = some ⟨-215246290755525915831364702222860520,-12893905868346738437002282523554509⟩ := by decide +kernel
theorem chunk019_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 48 12 = some ⟨-428079849483969350413397740565384,-13268087447852314208383520012949⟩ := by decide +kernel
theorem chunk019_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 60 12 = some ⟨-274048222103977788533061968414,-4291820579257175251310839286⟩ := by decide +kernel
theorem chunk019_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 72 12 = some ⟨-63594317516170137050426338,-452027191043766872705277⟩ := by decide +kernel
theorem chunk019_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 84 12 = some ⟨-5177315801567159984768,-14882776917628528987⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk019_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 72 12 12 chunk019_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 60 12 24 chunk019_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 48 12 36 chunk019_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 36 12 48 chunk019_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 24 12 60 chunk019_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 12 12 72 chunk019_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 19 0 12 84 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
