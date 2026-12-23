import MathProofs.SequentialBernFallSegA3000B3200Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 0 12 = some ⟨-31607943295646380513216863555697680453,-6871509220967058554050106647550534399⟩ := by decide +kernel
theorem chunk054_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 12 12 = some ⟨-112487684429052850038913016134012562448,-42674051194637327796337803991781460391⟩ := by decide +kernel
theorem chunk054_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 24 12 = some ⟨-128931988612235272022077209378795443628,-60028751755352156049026355738714017995⟩ := by decide +kernel
theorem chunk054_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 36 12 = some ⟨-82849132195277199597541859803445879660,-39822865207859231222422696625792053308⟩ := by decide +kernel
theorem chunk054_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 48 12 = some ⟨-31236029042122226707904318349764442905,-13300543411942281476807714803267043281⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk054_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 36 12 12 chunk054_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 24 12 24 chunk054_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 12 12 36 chunk054_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 54 0 12 48 chunk054_00 h01
  exact h00
theorem chunk055_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 0 12 = some ⟨-32191429558794154755981094066325550677,-7213757967129704036313644853718932633⟩ := by decide +kernel
theorem chunk055_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 12 12 = some ⟨-114977883399259329060655943311414190318,-44181093446764315066038641487733222754⟩ := by decide +kernel
theorem chunk055_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 24 12 = some ⟨-133166220645513308149201525854403734955,-62466483905611283734216815215294740151⟩ := by decide +kernel
theorem chunk055_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 36 12 = some ⟨-87052301212514219936593722776432464163,-42204973589182485969731661627470118115⟩ := by decide +kernel
theorem chunk055_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 48 12 = some ⟨-33647743752290693708350736899542031423,-14672033383501791493076680793040606936⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk055_04
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 36 12 12 chunk055_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 24 12 24 chunk055_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 12 12 36 chunk055_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 55 0 12 48 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3000B3200
