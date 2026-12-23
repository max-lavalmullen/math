import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 0 12 = some ⟨-38336938455098258522346251076076991187,-7190389994970316016707066427243629478⟩ := by decide +kernel
theorem chunk048_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 12 12 = some ⟨-142900562125727748474196653611299048720,-42789089645611317771991273045046212670⟩ := by decide +kernel
theorem chunk048_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 24 12 = some ⟨-152560786347989700996307052427398726924,-63357276459778065715568483246000672020⟩ := by decide +kernel
theorem chunk048_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 36 12 = some ⟨-94868297736074007980147803886875134651,-51711568991016947905801585737897255473⟩ := by decide +kernel
theorem chunk048_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 48 12 = some ⟨-40470814213995024144348515442789031978,-25182481854023247876443637710117447704⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk048_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 36 12 12 chunk048_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 24 12 24 chunk048_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 12 12 36 chunk048_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 48 0 12 48 chunk048_00 h01
  exact h00
theorem chunk049_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 0 12 = some ⟨-38648182221579808522942000235365826461,-6482473964661373260210115528333702505⟩ := by decide +kernel
theorem chunk049_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 12 12 = some ⟨-142765630340677431742282818730465611108,-40781222608317996071491357468651871734⟩ := by decide +kernel
theorem chunk049_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 24 12 = some ⟨-151807858534477181150632489404482785735,-61382505325612693402967015375378702730⟩ := by decide +kernel
theorem chunk049_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 36 12 = some ⟨-95865042635554714283107514409404439185,-51693489326068526036045509187458329445⟩ := by decide +kernel
theorem chunk049_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 48 12 = some ⟨-41526880386661798714953150464613705995,-25995948830607572032414470720294604408⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk049_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 36 12 12 chunk049_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 24 12 24 chunk049_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 12 12 36 chunk049_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 49 0 12 48 chunk049_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
