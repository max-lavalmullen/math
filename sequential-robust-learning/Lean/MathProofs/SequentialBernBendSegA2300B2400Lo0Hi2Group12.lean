import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 0 12 = some ⟨-75809814622559607500809847900227017105,-10483462359249076282068528673230157786⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 12 12 = some ⟨-226969100273974310662883658008116301668,-57156803347507641813148938169628235695⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 24 12 = some ⟨-165418969882767792051186966487195019660,-61974972778755646134321129890498690665⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 36 12 = some ⟨-59488100962014467593743543802722976519,-26322263925401735359716328230934706034⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk024_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 24 12 12 chunk024_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 12 12 24 chunk024_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 24 0 12 36 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 0 12 = some ⟨-79438263899847700046834235241765831851,-10438640513356401981052810013907623822⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 12 12 = some ⟨-234959950006562240483055949244020307546,-56540899946119699896751515143372436848⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 24 12 = some ⟨-171234793201267664150062111540076642088,-63431372218153490713086785339124525022⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 36 12 = some ⟨-62507117640111899288645350670145220277,-28646680800561701778745069599074690699⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk025_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 24 12 12 chunk025_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 12 12 24 chunk025_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 36 48 25 0 12 36 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
