import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 0 12 = some ⟨-77343023246425196955461197218529396114,9235071364040917222750927477959939151⟩ := by decide +kernel
theorem chunk018_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 12 12 = some ⟨-174783516545370972511226925206900900082,-28864993604299123012113793295945429705⟩ := by decide +kernel
theorem chunk018_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 24 12 = some ⟨-80887109990254353452377217152171967682,-2405621148266122279381056227475723685⟩ := by decide +kernel
theorem chunk018_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 36 12 = some ⟨-12526676670829011899725708764690435487,6416986160697324066591211841514320421⟩ := by decide +kernel
theorem chunk018_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 48 12 = some ⟨-683839152892588154369538670803919972,1883867676607953032305685544662628065⟩ := by decide +kernel
theorem chunk018_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 60 12 = some ⟨1557517527782743244884003467350048,207372868436481280978577769951284911⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk018_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 48 12 12 chunk018_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 36 12 24 chunk018_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 24 12 36 chunk018_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 12 12 48 chunk018_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 18 0 12 60 chunk018_00 h01
  exact h00
theorem chunk019_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 0 12 = some ⟨-95732355998144436902476476451594913278,6027197436014382550013064468818521404⟩ := by decide +kernel
theorem chunk019_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 12 12 = some ⟨-209847979005439328417211850781670629069,-43031075538799748725673625209163162166⟩ := by decide +kernel
theorem chunk019_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 24 12 = some ⟨-88499754543599516268579532332124040950,-8443382797019027997085983612180370471⟩ := by decide +kernel
theorem chunk019_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 36 12 = some ⟨-12427900965826616507401375832511777644,5183763150476029085483032647183097848⟩ := by decide +kernel
theorem chunk019_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 48 12 = some ⟨-545498098964786096911612364938745129,1752533517354375155404132515695866131⟩ := by decide +kernel
theorem chunk019_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 60 12 = some ⟨7654802902242838212649018358373111,192849379368511452026296067234617301⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk019_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 48 12 12 chunk019_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 36 12 24 chunk019_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 24 12 36 chunk019_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 12 12 48 chunk019_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 19 0 12 60 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
