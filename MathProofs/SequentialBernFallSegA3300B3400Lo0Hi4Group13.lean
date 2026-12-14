import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 0 12 = some ⟨-29971813034117556979398581383178279862,-1888475196736073592778117296098391970⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 12 12 = some ⟨-53452313105660142861544860179943199074,-13991221018789800083306172681791571190⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 24 12 = some ⟨-12408338036439168538089574076907497366,28157821308110805077948355391269801⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 36 12 = some ⟨2647993866155734480740413010775231243,7395143643844495545655037108461209341⟩ := by decide +kernel
theorem chunk026_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 48 12 = some ⟨1117735726519204235164882209576242362,2840751652396037764034534899975000759⟩ := by decide +kernel
theorem chunk026_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 60 12 = some ⟨152862916006402423192306367531792896,441380390771677292434874965689125506⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk026_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 48 12 12 chunk026_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 36 12 24 chunk026_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 24 12 36 chunk026_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 12 12 48 chunk026_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 26 0 12 60 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 0 12 = some ⟨-34290823671360174042901612579734874891,-3993278663011757601476428441019127624⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 12 12 = some ⟨-61863912757442716649290364929560591263,-19525536623993307272632450186434173114⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 24 12 = some ⟨-16478682690162725499304446949480080092,-3017404465624638974479363391030108016⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 36 12 = some ⟨2065347800918860489949078064452607679,6452923356574364239590749077158024624⟩ := by decide +kernel
theorem chunk027_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 48 12 = some ⟨1037051176102467787645171567091822810,2673071240243948137819155640225153658⟩ := by decide +kernel
theorem chunk027_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 60 12 = some ⟨143993114208329091646156672853180802,419622991555163249853528994061408595⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk027_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 48 12 12 chunk027_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 36 12 24 chunk027_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 24 12 36 chunk027_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 12 12 48 chunk027_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 27 0 12 60 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
