import MathProofs.SequentialBernFallSegA2600B2700Lo0Hi1Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 0 12 = some ⟨-11713379166167623834526289491854086317,-2361227661760743375465477041103262253⟩ := by decide +kernel
theorem chunk060_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 12 12 = some ⟨-57422431007593927795005972877518820183,-21437125069417475005699217620164645335⟩ := by decide +kernel
theorem chunk060_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 24 12 = some ⟨-103911242817492242310832931655770340267,-49139088518389266617979195922719552936⟩ := by decide +kernel
theorem chunk060_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 36 12 = some ⟨-117989098822249519034943589511511804997,-62899728459907803026969318676635998661⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk060_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 24 12 12 chunk060_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 12 12 24 chunk060_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 60 0 12 36 chunk060_00 h01
  exact h00
theorem chunk061_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 0 12 = some ⟨-12554684360712013028181834912926153061,-2725340217712252648590687846059129768⟩ := by decide +kernel
theorem chunk061_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 12 12 = some ⟨-61142288147544531767079574045576346252,-23661595437597931584542133677887024645⟩ := by decide +kernel
theorem chunk061_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 24 12 = some ⟨-110241338820840552868833726913092264457,-53587981475484043024397422748668712727⟩ := by decide +kernel
theorem chunk061_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 36 12 = some ⟨-125338333158937708897023367732788989961,-68368319268607636560557780127192034702⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h03 := chunk061_03
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 24 12 12 chunk061_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 12 12 24 chunk061_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 1 80 48 61 0 12 36 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2600B2700
