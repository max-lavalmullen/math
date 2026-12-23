import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 0 12 = some ⟨28129650401445870107176017137238295083,86387897838045980926773977840235298112⟩ := by decide +kernel
theorem chunk016_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 12 12 = some ⟨50459970036504401173630473770767324603,87946668858123515146434749710484025250⟩ := by decide +kernel
theorem chunk016_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 24 12 = some ⟨8684911137672820653106852356279270565,19635577882080497556341643432407965019⟩ := by decide +kernel
theorem chunk016_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 36 12 = some ⟨308715401564613945128487218554366223,1229869424749323882069151226733857934⟩ := by decide +kernel
theorem chunk016_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 48 12 = some ⟨3013338839909117816228726282535580,20709682205882715427335110280850380⟩ := by decide +kernel
theorem chunk016_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 60 12 = some ⟨8572522283867093121268482852073,100939657797217763456491532694262⟩ := by decide +kernel
theorem chunk016_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 72 12 = some ⟨7257464515937691497215230190,147044441354366590612780734781⟩ := by decide +kernel
theorem chunk016_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 84 12 = some ⟨1869812931762994797257000,64038461328593640370325390⟩ := by decide +kernel
theorem chunk016_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 96 12 = some ⟨145511650335216443357,8351434824633214493064⟩ := by decide +kernel
theorem chunk016_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 108 12 = some ⟨3355772826943198,336100233151290592⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk016_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 96 12 12 chunk016_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 84 12 24 chunk016_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 72 12 36 chunk016_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 60 12 48 chunk016_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 48 12 60 chunk016_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 36 12 72 chunk016_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 24 12 84 chunk016_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 12 12 96 chunk016_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 16 0 12 108 chunk016_00 h01
  exact h00
theorem chunk017_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 0 12 = some ⟨26598054360074827406143789090556602100,83461045000649701638175405073258660923⟩ := by decide +kernel
theorem chunk017_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 12 12 = some ⟨48015170247672253301952017505761159652,85795238970521172125671637119197035651⟩ := by decide +kernel
theorem chunk017_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 24 12 = some ⟨8540058779401891309818541861869408422,18904358486678996089830996309405827968⟩ := by decide +kernel
theorem chunk017_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 36 12 = some ⟨300241965043576445775638596754370382,1184343034063767747830443564703599085⟩ := by decide +kernel
theorem chunk017_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 48 12 = some ⟨2899031789110199288981240960888077,19834941118378724902461257811233357⟩ := by decide +kernel
theorem chunk017_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 60 12 = some ⟨8072329211611262879664605263476,97267317406093875659314400695268⟩ := by decide +kernel
theorem chunk017_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 72 12 = some ⟨6790452642037438043547186925,141403118670907598145392452027⟩ := by decide +kernel
theorem chunk017_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 84 12 = some ⟨1737786038874453053102730,60922017640044536576214790⟩ := by decide +kernel
theorem chunk017_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 96 12 = some ⟨133539148842280440216,8157332428629825323173⟩ := by decide +kernel
theorem chunk017_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 108 12 = some ⟨3125108612823751,328747540156482374⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk017_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 96 12 12 chunk017_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 84 12 24 chunk017_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 72 12 36 chunk017_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 60 12 48 chunk017_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 48 12 60 chunk017_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 36 12 72 chunk017_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 24 12 84 chunk017_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 12 12 96 chunk017_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 17 0 12 108 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
