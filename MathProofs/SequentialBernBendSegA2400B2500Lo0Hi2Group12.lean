import MathProofs.SequentialBernBendSegA2400B2500Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 0 12 = some ⟨-32587614439623606014389994850758383939,-2876084165147463012893220520126997349⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 12 12 = some ⟨-110696266711528303913278353491068539688,-28200870093512261617725766933435813867⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 24 12 = some ⟨-92159853727058511337906100229706594966,-33725574325533167567043721760134237750⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 36 12 = some ⟨-35710225162274342840260484649367110427,-12844199800555671060615231950861822547⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk024_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 24 12 12 chunk024_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 12 12 24 chunk024_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 24 0 12 36 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 0 12 = some ⟨-37529057249810451678240622624111096037,-4195048491942563310734062851327480253⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 12 12 = some ⟨-124866801157694654591256124782025776695,-33737085695507907505701978434560807105⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 24 12 = some ⟨-100524744346648460537765088425338164045,-38683019077500555443654543345242512338⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 36 12 = some ⟨-38204513837444806833314456466204105109,-14647657944201390046590586032622958014⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk025_03
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 24 12 12 chunk025_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 12 12 24 chunk025_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 48 48 25 0 12 36 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2400B2500
