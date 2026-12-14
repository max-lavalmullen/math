import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 0 12 = some ⟨346722856063144550601853486086901446,1293566195226211367170330716310080452⟩ := by decide +kernel
theorem chunk004_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 12 12 = some ⟨1696560943996659493750426030783910340,5908764746436362244062474089179041491⟩ := by decide +kernel
theorem chunk004_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 24 12 = some ⟨1913183831144077785784657058042808690,7758026801986368930826583224509223910⟩ := by decide +kernel
theorem chunk004_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 36 12 = some ⟨1027593894938812408919421744078114184,5161123858660663101595359338132115401⟩ := by decide +kernel
theorem chunk004_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 48 12 = some ⟨319672762692330747085479920167788704,2128931139770421334812216060168214597⟩ := by decide +kernel
theorem chunk004_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 60 12 = some ⟨61682109875140797378997339877937476,567558609297809233922228241231337446⟩ := by decide +kernel
theorem chunk004_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 72 12 = some ⟨7951935343775418453840155624070037,102011970911055805579017148200837293⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk004_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 60 12 12 chunk004_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 48 12 24 chunk004_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 36 12 36 chunk004_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 24 12 48 chunk004_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 12 12 60 chunk004_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 4 0 12 72 chunk004_00 h01
  exact h00
theorem chunk005_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 0 12 = some ⟨540982771870481995838855987920786631,2092968241435298724828944315822962025⟩ := by decide +kernel
theorem chunk005_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 12 12 = some ⟨2586903954500826776868846572803647988,9150141633172357058927245393008865546⟩ := by decide +kernel
theorem chunk005_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 24 12 = some ⟨2616955100461907026293177968919777563,11256226513861535965737791658838042837⟩ := by decide +kernel
theorem chunk005_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 36 12 = some ⟨1241195919217726579967014421757648512,6911030880719580375027249427005698158⟩ := by decide +kernel
theorem chunk005_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 48 12 = some ⟨354777047781213014900149759080742626,2649680284652752276625648261302958011⟩ := by decide +kernel
theorem chunk005_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 60 12 = some ⟨63732942731027714981269215622093350,668432269889921724688389130007083089⟩ := by decide +kernel
theorem chunk005_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 72 12 = some ⟨8462211649555820977807995484744334,115820688523834300612030348225650434⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk005_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 60 12 12 chunk005_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 48 12 24 chunk005_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 36 12 36 chunk005_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 24 12 48 chunk005_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 12 12 60 chunk005_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 5 0 12 72 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
