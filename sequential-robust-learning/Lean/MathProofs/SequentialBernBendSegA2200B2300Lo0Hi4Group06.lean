import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 0 12 = some ⟨-10835693854913608695425222344345592404,7258038102600721220916188608885550378⟩ := by decide +kernel
theorem chunk012_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 12 12 = some ⟨-38517505428061686030618246997667753422,12649287893357282837845147953375944852⟩ := by decide +kernel
theorem chunk012_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 24 12 = some ⟨-36074680697651314196602161458081442440,4832516178845413366708829549993156942⟩ := by decide +kernel
theorem chunk012_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 36 12 = some ⟨-11384819467783532284605889216931296693,2328050506463685993831438991456018486⟩ := by decide +kernel
theorem chunk012_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 48 12 = some ⟨-829318718372573548564132559150787062,2318212622305344824591567012200328521⟩ := by decide +kernel
theorem chunk012_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 60 12 = some ⟨104782774165358739295085739235190472,915394630423788222569037176371744849⟩ := by decide +kernel
theorem chunk012_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 72 12 = some ⟨31837949417946558048951992797085412,185985629683689844542711193183950316⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk012_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 60 12 12 chunk012_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 48 12 24 chunk012_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 36 12 36 chunk012_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 24 12 48 chunk012_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 12 12 60 chunk012_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 12 0 12 72 chunk012_00 h01
  exact h00
theorem chunk013_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 0 12 = some ⟨-16823170050949450565179138357789623508,6476854734065350043676849108620309956⟩ := by decide +kernel
theorem chunk013_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 12 12 = some ⟨-56696560385776483126743126619454711310,5787158702334647212645730700946915776⟩ := by decide +kernel
theorem chunk013_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 24 12 = some ⟨-47700798963980533614266065488073474595,-1254723487475444551988597745703885129⟩ := by decide +kernel
theorem chunk013_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 36 12 = some ⟨-13901824919956248461080755484315347807,554770098106357649907967982498183917⟩ := by decide +kernel
theorem chunk013_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 48 12 = some ⟨-916384032038598748930113317661558555,2210534536099441227070898059499485080⟩ := by decide +kernel
theorem chunk013_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 60 12 = some ⟨125361580395300630659427417512383010,951358914220157541917414613044512915⟩ := by decide +kernel
theorem chunk013_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 72 12 = some ⟨34663404180880935439812396243889632,190168111623456232130789828124851143⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk013_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 60 12 12 chunk013_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 48 12 24 chunk013_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 36 12 36 chunk013_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 24 12 48 chunk013_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 12 12 60 chunk013_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 13 0 12 72 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
