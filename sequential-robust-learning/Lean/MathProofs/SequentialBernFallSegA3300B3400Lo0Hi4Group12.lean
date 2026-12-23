import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 0 12 = some ⟨-20978879774893435792022083580589121217,2697130456287710113424283641870795893⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 12 12 = some ⟨-36047686723875345091480644567489779904,-2555871098144845460029049246743873235⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 24 12 = some ⟨-4851857651943189049520418172997728294,6591761671807413678506804589425626197⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 36 12 = some ⟨3692027719842739033652931457140588328,9111127650236460793886662170572732960⟩ := by decide +kernel
theorem chunk024_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 48 12 = some ⟨1256399916750532774456405680667161563,3104200636661109644544015375326475142⟩ := by decide +kernel
theorem chunk024_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 60 12 = some ⟨168813874321277009722050355222396985,479770282363064442017978124052918504⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk024_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 48 12 12 chunk024_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 36 12 24 chunk024_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 24 12 36 chunk024_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 12 12 48 chunk024_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 24 0 12 60 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 0 12 = some ⟨-25465960451128915732648496005468292270,345027036047820217666591631554367965⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 12 12 = some ⟨-44710967493794565635042426099708119696,-8280677239381517167965101607998484905⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 24 12 = some ⟨-8485916571040303473540140484719698973,3226751339262634183960920901583525938⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 36 12 = some ⟨3190136364534591335017008641346570942,8283798561429320942534134153303193137⟩ := by decide +kernel
theorem chunk025_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 48 12 = some ⟨1187069101109449940130599451524826864,2972186862573763315935120521481027526⟩ := by decide +kernel
theorem chunk025_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 60 12 = some ⟨161053289736001412912522014866814526,461544238659382016763719162333504093⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk025_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 48 12 12 chunk025_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 36 12 24 chunk025_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 24 12 36 chunk025_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 12 12 48 chunk025_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 25 0 12 60 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
