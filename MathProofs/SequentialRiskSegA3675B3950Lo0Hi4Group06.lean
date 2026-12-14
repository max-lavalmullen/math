import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 0 12 = some ⟨6576437142140123825626718678228833187,20553180635669529648223293182572808761⟩ := by decide +kernel
theorem chunk012_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 12 12 = some ⟨30572202331852033544602623538304506107,62860244511700935917623207593804580710⟩ := by decide +kernel
theorem chunk012_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 24 12 = some ⟨27497697391674472955453567484861686494,52363936941785217802898975006678461893⟩ := by decide +kernel
theorem chunk012_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 36 12 = some ⟨10587924776960928684592783808449977968,20826037370019724287960257468363293855⟩ := by decide +kernel
theorem chunk012_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 48 12 = some ⟨2179968843806250275230566017203954088,4751237452926561915399081603580907821⟩ := by decide +kernel
theorem chunk012_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 60 12 = some ⟨262559844974548985404645401993248110,659163150591334106130427914174796875⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk012_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 48 12 12 chunk012_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 36 12 24 chunk012_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 24 12 36 chunk012_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 12 12 48 chunk012_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 12 0 12 60 chunk012_00 h01
  exact h00
theorem chunk013_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 0 12 = some ⟨7945362142399220246879719975650381909,24055934268961850780659189975224615095⟩ := by decide +kernel
theorem chunk013_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 12 12 = some ⟨36269438229798177856053759025854023850,71051594841743986964921703133756707101⟩ := by decide +kernel
theorem chunk013_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 24 12 = some ⟨31765421175892291172827991872338231999,57563422528905762796095450754863627801⟩ := by decide +kernel
theorem chunk013_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 36 12 = some ⟨11878758197964403467395720378551069346,22633854570152159958208501131099740276⟩ := by decide +kernel
theorem chunk013_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 48 12 = some ⟨2387385358945803721657441277402973205,5127419866974897831002803063611184677⟩ := by decide +kernel
theorem chunk013_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 60 12 = some ⟨281975795841758041422423304359570425,706980082292151451168210053329446580⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk013_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 48 12 12 chunk013_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 36 12 24 chunk013_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 24 12 36 chunk013_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 12 12 48 chunk013_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 13 0 12 60 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
