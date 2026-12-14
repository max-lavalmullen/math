import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 0 12 = some ⟨-310379706354418380151724210382165326748,21638857698179310373803568734427358662⟩ := by decide +kernel
theorem chunk028_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 12 12 = some ⟨-541929236153707544054679339914241527713,-127719885758731014783280202470717514042⟩ := by decide +kernel
theorem chunk028_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 24 12 = some ⟨-180184551376954275984775721690639027205,-66692089236346139612884049327053740717⟩ := by decide +kernel
theorem chunk028_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 36 12 = some ⟨-18474906924220428024573885770293477458,-3205480863262217305404499312900913350⟩ := by decide +kernel
theorem chunk028_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 48 12 = some ⟨-194008056015540292198898438757043229,774871905646322080755550171049723694⟩ := by decide +kernel
theorem chunk028_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 60 12 = some ⟨11480889220499682162327221274089197,93149927275861285750457757890071928⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk028_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 48 12 12 chunk028_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 36 12 24 chunk028_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 24 12 36 chunk028_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 12 12 48 chunk028_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 0 12 60 chunk028_00 h01
  exact h00
theorem chunk029_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 0 12 = some ⟨-328359464926378274169795172723106188067,37335825477524810798851968475106375447⟩ := by decide +kernel
theorem chunk029_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 12 12 = some ⟨-560761617486488283290885447570445685654,-120870957859862512358550547086479191198⟩ := by decide +kernel
theorem chunk029_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 24 12 = some ⟨-193148727967541736389614046038706013655,-73013169490030949438105273330856958198⟩ := by decide +kernel
theorem chunk029_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 36 12 = some ⟨-20170519672890806204830777780124888867,-4289850324420250816327622795921065745⟩ := by decide +kernel
theorem chunk029_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 48 12 = some ⟨-230290894889996858081678181731488269,650295380760388280210784848361472476⟩ := by decide +kernel
theorem chunk029_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 60 12 = some ⟨10746309164833867044024834267134079,86075048595029240718151764474775129⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk029_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 48 12 12 chunk029_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 36 12 24 chunk029_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 24 12 36 chunk029_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 12 12 48 chunk029_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 0 12 60 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
