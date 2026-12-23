import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk078_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 78 0 12 = some ⟨-26690160447070682967723152895483962246,-6459469892247801959880364517038941078⟩ := by decide +kernel
theorem chunk078_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 78 12 12 = some ⟨-113018695127833228666542491755227098298,-42034266821167319380291828289545505942⟩ := by decide +kernel
theorem chunk078_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 78 24 12 = some ⟨-180279271045734317903202498658534763701,-79871804756417580639655874855630122300⟩ := by decide +kernel

theorem row078 : row 78 = some (R 78) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk078_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 78 12 12 12 chunk078_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 78 0 12 24 chunk078_00 h01
  exact h00
theorem chunk079_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 79 0 12 = some ⟨-26137081378631475044383441132725485530,-6291840941588539400910185992118880627⟩ := by decide +kernel
theorem chunk079_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 79 12 12 = some ⟨-110897029402649034578072782993576416070,-41050490325386232912623716533660344079⟩ := by decide +kernel
theorem chunk079_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 79 24 12 = some ⟨-179160002638216959503420746886409400046,-78837973972266453838020388541338255280⟩ := by decide +kernel

theorem row079 : row 79 = some (R 79) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h02 := chunk079_02
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 79 12 12 12 chunk079_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 36 79 0 12 24 chunk079_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
