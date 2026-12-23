import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 0 12 = some ⟨99103420847486746285967324560452090,3132218107653607316572556844474793351⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 12 12 = some ⟨3082169527805513536384056923632566143,15316376467025199343029309220976053303⟩ := by decide +kernel
theorem chunk042_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 24 12 = some ⟨4956738623107579451596374322482904427,26185269935606758779067408588823587797⟩ := by decide +kernel
theorem chunk042_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 36 12 = some ⟨5868464948101392334479154752314413066,29673683013270787558557695575179352457⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk042_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 24 12 12 chunk042_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 12 12 24 chunk042_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 42 0 12 36 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 0 12 = some ⟨-315246604911375700538555281531109138,2997285404225501306005650270023425244⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 12 12 = some ⟨1176595845710696008215689142317151405,14166378786654654362504759516559649243⟩ := by decide +kernel
theorem chunk043_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 24 12 = some ⟨1145631414338259713436813363167024182,23394658501248962220144939352022646058⟩ := by decide +kernel
theorem chunk043_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 36 12 = some ⟨1325479096620273335203117872576166140,25950344884836732857951009492085495859⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk043_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 24 12 12 chunk043_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 12 12 24 chunk043_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 43 0 12 36 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
