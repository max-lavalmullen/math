import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 0 12 = some ⟨-840267879919725870443551855630108598,13374252314265748698433442522097248625⟩ := by decide +kernel
theorem chunk010_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 12 12 = some ⟨1203558635200561792584082822722399165,40681039974904593183000148055226390306⟩ := by decide +kernel
theorem chunk010_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 24 12 = some ⟨-8134441462099428371226780330925652135,34768936064452670542666916460897798527⟩ := by decide +kernel
theorem chunk010_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 36 12 = some ⟨-7580661858782926821409809463206673064,13539619732502786495284795024093218832⟩ := by decide +kernel
theorem chunk010_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 48 12 = some ⟨-1793446248490513801289209491220586464,2999177499098853419149458937482424657⟩ := by decide +kernel
theorem chunk010_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 60 12 = some ⟨-190666629380224092565836635012219562,362562893596254789673878453825737601⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk010_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 48 12 12 chunk010_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 36 12 24 chunk010_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 24 12 36 chunk010_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 12 12 48 chunk010_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 10 0 12 60 chunk010_00 h01
  exact h00
theorem chunk011_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 0 12 = some ⟨-3361157898144067610358732274864366949,15581114792128902456383293949745700889⟩ := by decide +kernel
theorem chunk011_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 12 12 = some ⟨-5531597045873005734958598657022849398,42344742551288616012966563673916627641⟩ := by decide +kernel
theorem chunk011_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 24 12 = some ⟨-15714080607289302243296523263459282771,33838933307047254200215852377726986005⟩ := by decide +kernel
theorem chunk011_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 36 12 = some ⟨-9503284810933520215646610464231388689,13759842120151289206372102082689359529⟩ := by decide +kernel
theorem chunk011_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 48 12 = some ⟨-1861863133632431046452281770627832622,2954239479748026326982765426654650530⟩ := by decide +kernel
theorem chunk011_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 60 12 = some ⟨-170796987478322453808451047189281632,344677453113594642200520722478973060⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk011_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 48 12 12 chunk011_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 36 12 24 chunk011_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 24 12 36 chunk011_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 12 12 48 chunk011_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 11 0 12 60 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
