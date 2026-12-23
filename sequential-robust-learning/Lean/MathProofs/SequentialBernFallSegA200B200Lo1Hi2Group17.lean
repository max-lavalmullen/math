import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 0 12 = some ⟨-74147802904672748106310924477244907667,-59111831634019515960619352629328995652⟩ := by decide +kernel
theorem chunk034_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 12 12 = some ⟨-78784558929373461851086823109093361027,-63255792769588274300666942938908435058⟩ := by decide +kernel
theorem chunk034_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 24 12 = some ⟨-73288483440103565648980732392203902493,-59208652419994144463770947646545001955⟩ := by decide +kernel
theorem chunk034_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 36 12 = some ⟨-60811901343663775777977777722926017567,-49125376341486587789033450227906363905⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk034_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 24 12 12 chunk034_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 12 12 24 chunk034_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 34 0 12 36 chunk034_00 h01
  exact h00
theorem chunk035_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 0 12 = some ⟨-79673776058239742874454895783880587154,-63320177074142122449841348063405811622⟩ := by decide +kernel
theorem chunk035_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 12 12 = some ⟨-84364413126017091849555999451157577357,-67848644348641699804277107487631398029⟩ := by decide +kernel
theorem chunk035_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 24 12 = some ⟨-78499531381576508674487514180109701477,-63297122958435410793369717550674822238⟩ := by decide +kernel
theorem chunk035_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 36 12 = some ⟨-64995306988116405905535939508153301672,-52592801761277089326499528077263447743⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk035_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 24 12 12 chunk035_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 12 12 24 chunk035_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 1 2 96 48 35 0 12 36 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
