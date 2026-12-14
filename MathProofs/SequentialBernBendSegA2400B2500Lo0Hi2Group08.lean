import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 0 12 = some ⟨-4526008582231398174646350463347253507,3922393925102235423016363929622215136⟩ := by decide +kernel
theorem chunk016_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 12 12 = some ⟨-18035081066412809292580918972778235031,8138887420572228014736082028203499175⟩ := by decide +kernel
theorem chunk016_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 24 12 = some ⟨-23917266798588111657463780074056105296,3695911682546204669975012548980370187⟩ := by decide +kernel
theorem chunk016_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 36 12 = some ⟨-12787046334898051900439696803158313042,1244809964501215160232642464162052859⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk016_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 24 12 12 chunk016_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 12 12 24 chunk016_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 16 0 12 36 chunk016_00 h01
  exact h00
theorem chunk017_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 0 12 = some ⟨-6621526807293800887612301321687720433,3691413793890797876881735821140839277⟩ := by decide +kernel
theorem chunk017_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 12 12 = some ⟨-26001055369624816672902824513305612097,5237100671959019583022658789273156040⟩ := by decide +kernel
theorem chunk017_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 24 12 = some ⟨-31644351377407691388542212445050043583,-223982627234258944274982701054153578⟩ := by decide +kernel
theorem chunk017_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 36 12 = some ⟨-15899361959442313833266352615508807821,-546279280233110684922381781056332538⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk017_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 24 12 12 chunk017_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 12 12 24 chunk017_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 17 0 12 36 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
