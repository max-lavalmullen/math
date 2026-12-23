import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 0 12 = some ⟨-7743371823163786297047158629835192700,2262400202226689514385819807915003324⟩ := by decide +kernel
theorem chunk004_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 12 12 = some ⟨-24889962198628771466485335527962346074,5521467110973353789271926943785943150⟩ := by decide +kernel
theorem chunk004_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 24 12 = some ⟨-17902391249647337782028598991241182495,3735462152935030000135312344698185759⟩ := by decide +kernel
theorem chunk004_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 36 12 = some ⟨-4723252035692647705722902415087565751,1015939975644920851916804748121869943⟩ := by decide +kernel
theorem chunk004_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 48 12 = some ⟨-534317954616845368974635763429456960,123181066364359164933039262778106859⟩ := by decide +kernel
theorem chunk004_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 60 12 = some ⟨-27782861539176207492815483230715622,6968936918406238837184607248496413⟩ := by decide +kernel
theorem chunk004_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 72 12 = some ⟨-694198186205553163955782526735930,188529199382517084744853750549195⟩ := by decide +kernel
theorem chunk004_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 84 12 = some ⟨-8574942903316678654065182543999,2515631436800091850457881428287⟩ := by decide +kernel
theorem chunk004_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 96 12 = some ⟨-53124406760777833940769165283,16653373123915783675024325011⟩ := by decide +kernel
theorem chunk004_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 108 12 = some ⟨-168140981761399386854271921,55936497433711951009436890⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk004_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 96 12 12 chunk004_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 84 12 24 chunk004_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 72 12 36 chunk004_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 60 12 48 chunk004_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 48 12 60 chunk004_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 36 12 72 chunk004_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 24 12 84 chunk004_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 12 12 96 chunk004_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 4 0 12 108 chunk004_00 h01
  exact h00
theorem chunk005_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 0 12 = some ⟨-12884651026592329119543681498666579461,2635898674323670254775935828116658346⟩ := by decide +kernel
theorem chunk005_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 12 12 = some ⟨-39521121027911573187906676929307534946,5069401665279660112504619688886601433⟩ := by decide +kernel
theorem chunk005_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 24 12 = some ⟨-26273189731217696555620368970764558663,3060652590014833490887272320847824339⟩ := by decide +kernel
theorem chunk005_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 36 12 = some ⟨-6204034129429578139857046893197476831,781874563637788186021878357323378850⟩ := by decide +kernel
theorem chunk005_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 48 12 = some ⟨-613699674587561844294151503794308622,88132864835130936780011378767148275⟩ := by decide +kernel
theorem chunk005_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 60 12 = some ⟨-27515594034069143944128165580387626,4572651184240571024786335804527570⟩ := by decide +kernel
theorem chunk005_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 72 12 = some ⟨-590192394749663108340771389811914,112297185755792727327290966198195⟩ := by decide +kernel
theorem chunk005_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 84 12 = some ⟨-6266421753100810082822529625005,1331160004103575650033689064489⟩ := by decide +kernel
theorem chunk005_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 96 12 = some ⟨-33569388633857879640205535343,7872935175373435885461850401⟩ := by decide +kernel
theorem chunk005_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 108 12 = some ⟨-92128628957568492237823857,23548679413667023766901505⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk005_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 96 12 12 chunk005_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 84 12 24 chunk005_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 72 12 36 chunk005_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 60 12 48 chunk005_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 48 12 60 chunk005_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 36 12 72 chunk005_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 24 12 84 chunk005_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 12 12 96 chunk005_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 5 0 12 108 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
