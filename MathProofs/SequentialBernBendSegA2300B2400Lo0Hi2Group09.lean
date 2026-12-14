import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 0 12 = some ⟨-34375803354155345322737100846980345356,-1351952705692804213954167714698055803⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 12 12 = some ⟨-118446271375588647346599255310264124868,-22887498050251151804537316969815140025⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 24 12 = some ⟨-100783922696216342005108418326037441472,-29162942247819028726630011157448875592⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 36 12 = some ⟨-39756635323573208234782285950404697737,-10950774034898117979691848455263067887⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk018_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 24 12 12 chunk018_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 12 12 24 chunk018_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 18 0 12 36 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 0 12 = some ⟨-41600110149207511036331625201356549037,-3150851482498366773874228109932846545⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 12 12 = some ⟨-139885183046937181574525335814958938603,-30830388490863415242723133380612219351⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 24 12 = some ⟨-113651239533400229471412535140863272487,-36407755784402295628365899150189346679⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 36 12 = some ⟨-43480184359191632350624727999900951256,-13450664858128851062851456067024733064⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk019_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 24 12 12 chunk019_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 12 12 24 chunk019_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 19 0 12 36 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
