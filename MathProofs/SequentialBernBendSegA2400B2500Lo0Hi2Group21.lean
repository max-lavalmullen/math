import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 0 12 = some ⟨-43391763085444099320455088687314142211,50025292741649098022389764397431144277⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 12 12 = some ⟨-89251789891596112857514671970655738976,87290611537802994612870582325095096361⟩ := by decide +kernel
theorem chunk042_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 24 12 = some ⟨-101039340419304520583929474931933764794,-8292459262086155709726389410475217709⟩ := by decide +kernel
theorem chunk042_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 36 12 = some ⟨-70212080427367323078271185945379219878,-31860233857448754771956473553826284068⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk042_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 24 12 12 chunk042_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 12 12 24 chunk042_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 42 0 12 36 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 0 12 = some ⟨-37502366179855291859595490746948880041,60766403354576579322768438840068873126⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 12 12 = some ⟨-66165175885772600877293782674268658626,117746064369425525137299207397529171731⟩ := by decide +kernel
theorem chunk043_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 24 12 = some ⟨-87008862043970094442992043243328000932,7454623596236453077063277181641957291⟩ := by decide +kernel
theorem chunk043_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 36 12 = some ⟨-70643800001739938203526545899605489948,-30432103124749789904019035502249195670⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk043_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 24 12 12 chunk043_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 12 12 24 chunk043_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 43 0 12 36 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
