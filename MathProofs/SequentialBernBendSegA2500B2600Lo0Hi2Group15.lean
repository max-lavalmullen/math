import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 0 12 = some ⟨-9761578673985044743148318788261407135,302679363527071458821478846236745863⟩ := by decide +kernel
theorem chunk030_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 12 12 = some ⟨-42701398106210770349416287027204516582,-8274929090822834378309907685302995518⟩ := by decide +kernel
theorem chunk030_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 24 12 = some ⟨-59356118727168302919823834199669485262,-19141838136100939504105672285120381506⟩ := by decide +kernel
theorem chunk030_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 36 12 = some ⟨-43726418605968340472693519425571565348,-16141814978162701194881621727267413896⟩ := by decide +kernel
theorem chunk030_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 48 12 = some ⟨-19096648846399979769976874450961640846,-6488193610549822383220167148183599737⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk030_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 36 12 12 chunk030_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 24 12 24 chunk030_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 12 12 36 chunk030_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 30 0 12 48 chunk030_00 h01
  exact h00
theorem chunk031_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 0 12 = some ⟨-11308893988294087994658514105907832573,-173708292889528063407340841349574660⟩ := by decide +kernel
theorem chunk031_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 12 12 = some ⟨-49036251422181572153930708877991913080,-11061547400805165686027658939891668055⟩ := by decide +kernel
theorem chunk031_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 24 12 = some ⟨-66540892321035915214277261053763061982,-23117018051282120138170010500630493272⟩ := by decide +kernel
theorem chunk031_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 36 12 = some ⟨-47600159757151453206226428177842447996,-18865577903991629766694335214613555280⟩ := by decide +kernel
theorem chunk031_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 48 12 = some ⟨-20497143836383278412327963865766399241,-7484712685071127924271927619894227909⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk031_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 36 12 12 chunk031_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 24 12 24 chunk031_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 12 12 36 chunk031_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 31 0 12 48 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
