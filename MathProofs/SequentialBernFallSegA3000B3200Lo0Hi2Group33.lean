import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk066_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 0 12 = some ⟨-30178567739641826981664673659078722599,-7491313740835010004680146919322725296⟩ := by decide +kernel
theorem chunk066_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 12 12 = some ⟨-113716168852567897660118647542862786505,-43996788338146174769804143066335327902⟩ := by decide +kernel
theorem chunk066_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 24 12 = some ⟨-156337430494081613616206717769082160759,-69695085935977205124722958134896152538⟩ := by decide +kernel
theorem chunk066_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 36 12 = some ⟨-126710554793631470367184931452300961132,-57315580497310955643474562468541655244⟩ := by decide +kernel
theorem chunk066_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 48 12 = some ⟨-60626205660007250844838674147071026397,-26339606324279841617068012036486029789⟩ := by decide +kernel

theorem row066 : row 66 = some (R 66) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk066_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 36 12 12 chunk066_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 24 12 24 chunk066_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 12 12 36 chunk066_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 66 0 12 48 chunk066_00 h01
  exact h00
theorem chunk067_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 0 12 = some ⟨-29303557616563059981164360283344098459,-7278057236599246733491313535827310438⟩ := by decide +kernel
theorem chunk067_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 12 12 = some ⟨-111267491675467789793760473996089863478,-42788590984976411339082827198234794061⟩ := by decide +kernel
theorem chunk067_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 24 12 = some ⟨-155952614689033830642714355204874089295,-68895764037325521295094309975682546146⟩ := by decide +kernel
theorem chunk067_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 36 12 = some ⟨-128984032536946962441605292985146658170,-57807953910629582067219812513320916647⟩ := by decide +kernel
theorem chunk067_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 48 12 = some ⟨-62845039221102256903328740105425260391,-27081175820052144529297827277169804443⟩ := by decide +kernel

theorem row067 : row 67 = some (R 67) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk067_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 36 12 12 chunk067_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 24 12 24 chunk067_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 12 12 36 chunk067_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 67 0 12 48 chunk067_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
