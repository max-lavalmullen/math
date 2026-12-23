import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 0 12 = some ⟨-161960150126864158736173546643676196099,-9656938142882383868273963626376057011⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 12 12 = some ⟨-395532439068207236411555163724831901079,-61798714562339384155062215670734307488⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 24 12 = some ⟨-199698611224403532614046164554572120286,-59168964619611765500613408202445480767⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 36 12 = some ⟨-44697454849736026699455148804535668564,-13034087845144966042173328592204051666⟩ := by decide +kernel
theorem chunk024_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 48 12 = some ⟨-3749925853507602457728757733949373507,275712363003477390743868997110254091⟩ := by decide +kernel
theorem chunk024_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 60 12 = some ⟨56988118078400354027122626595365522,724426456258023020790543843963081848⟩ := by decide +kernel
theorem chunk024_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 72 12 = some ⟨16175838393941789960926857051959422,118170114166579803764568872289656433⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk024_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 60 12 12 chunk024_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 48 12 24 chunk024_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 36 12 36 chunk024_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 24 12 48 chunk024_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 12 12 60 chunk024_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 0 12 72 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 0 12 = some ⟨-171851637125556583093985663067775291735,-4709852638343509550878282766230524964⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 12 12 = some ⟨-414252105298700599560475026790360499770,-59017488453413399688241745983717009078⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 24 12 = some ⟨-211051839348218782340688096785141890123,-62492250750082133066976834193165950898⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 36 12 = some ⟨-47445234778175362681734782359867166796,-15158845800540453491025796484940763052⟩ := by decide +kernel
theorem chunk025_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 48 12 = some ⟨-4273576619729105341511623597107294150,-76995990884785180934359819424136874⟩ := by decide +kernel
theorem chunk025_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 60 12 = some ⟨40387985701282743090695614719012353,654696286010989444714628713310565833⟩ := by decide +kernel
theorem chunk025_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 72 12 = some ⟨14498665369535912979971808672896601,108826308115441078218419176511485909⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk025_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 60 12 12 chunk025_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 48 12 24 chunk025_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 36 12 36 chunk025_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 24 12 48 chunk025_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 12 12 60 chunk025_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 0 12 72 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
