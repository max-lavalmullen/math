import MathProofs.SequentialBernFallSegA3200B3300Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk056_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 0 12 = some ⟨-36584172023017926267728757816787487018,-12261428432616793112058574172902673418⟩ := by decide +kernel
theorem chunk056_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 12 12 = some ⟨-111198195765050441130955718962935336956,-57393500163568104782269169947938299880⟩ := by decide +kernel
theorem chunk056_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 24 12 = some ⟨-101365171368036867362553329475100848098,-56618649885964984793339740557354137446⟩ := by decide +kernel
theorem chunk056_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 36 12 = some ⟨-42628039815409850600934014973407169050,-22484583002979545032204244433848423990⟩ := by decide +kernel

theorem row056 : row 56 = some (R 56) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk056_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 24 12 12 chunk056_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 12 12 24 chunk056_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 56 0 12 36 chunk056_00 h01
  exact h00
theorem chunk057_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 0 12 = some ⟨-36343882033724886124967314545211884055,-12422177365984226193127503200883693063⟩ := by decide +kernel
theorem chunk057_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 12 12 = some ⟨-111598513644883110923748911432965674240,-57868418205308272596857175896272208395⟩ := by decide +kernel
theorem chunk057_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 24 12 = some ⟨-104012467354856786787587907249240541346,-58007654404055554643709272691769987083⟩ := by decide +kernel
theorem chunk057_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 36 12 = some ⟨-44865522464961246525055315406962651856,-23666393293800447937959443770017942172⟩ := by decide +kernel

theorem row057 : row 57 = some (R 57) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk057_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 24 12 12 chunk057_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 12 12 24 chunk057_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 48 57 0 12 36 chunk057_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3200B3300
