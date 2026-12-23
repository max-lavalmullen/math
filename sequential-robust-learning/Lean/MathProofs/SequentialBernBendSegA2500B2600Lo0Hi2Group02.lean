import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 0 12 = some ⟨22202857213315989496922972828951359,62167216749955033907397690878143150⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 12 12 = some ⟨139850615703409733986354532019471302,347398794800698842855492144392722004⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 24 12 = some ⟨270155979609299330376284283934286780,676466037709559878601803717408272997⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 36 12 = some ⟨311353856219491294629138812967257409,811286530982081792666065407667177167⟩ := by decide +kernel
theorem chunk004_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 48 12 = some ⟨254938687370614007449998365816990627,701022235502897693568567861406581345⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk004_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 36 12 12 chunk004_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 24 12 24 chunk004_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 12 12 36 chunk004_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 4 0 12 48 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 0 12 = some ⟨41473754981687653449644678757178709,105819979594342028992366852191702734⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 12 12 = some ⟨261762979989799227022832729276588756,586786431485862716470573684749870914⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 24 12 = some ⟨500233622446848667400387773245325430,1133831282324565781192415536891029810⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 36 12 = some ⟨565989393019262288744068127316780146,1339531889564522165220438949121507757⟩ := by decide +kernel
theorem chunk005_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 48 12 = some ⟨453740560754641899250700961378819655,1138535515977696645562409792188358091⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk005_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 36 12 12 chunk005_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 24 12 24 chunk005_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 12 12 36 chunk005_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 5 0 12 48 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
