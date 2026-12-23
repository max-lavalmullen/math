import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 0 12 = some ⟨-5688425614535075979145402198181609319,-644645565926401647725850210676111124⟩ := by decide +kernel
theorem chunk012_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 12 12 = some ⟨-27326189925887744153825583765902561728,-5665068557661091140162999119162109876⟩ := by decide +kernel
theorem chunk012_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 24 12 = some ⟨-47401374785708556067803798608868575739,-10316147273753871909731924582466421805⟩ := by decide +kernel
theorem chunk012_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 36 12 = some ⟨-49783316577495096674522438583594702864,-9925826410712938830597239473858032292⟩ := by decide +kernel
theorem chunk012_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 48 12 = some ⟨-36169714149996962909368691011801444448,-6335476101380039841717070503738792902⟩ := by decide +kernel
theorem chunk012_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 60 12 = some ⟨-19459245168212607267932539900498002208,-2962570529598200126111172287505231829⟩ := by decide +kernel
theorem chunk012_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 72 12 = some ⟨-8070797028564179525740136341306728800,-1072576311994184237493547538378134966⟩ := by decide +kernel
theorem chunk012_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 84 12 = some ⟨-2643811722992057504464933232110573110,-309839785837406346515747966275045478⟩ := by decide +kernel
theorem chunk012_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 96 12 = some ⟨-698813966165809051659524750716994452,-72385717638199981292501574173072782⟩ := by decide +kernel
theorem chunk012_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 108 12 = some ⟨-150881972034582959316645895119141750,-13936109551204857968502440133623060⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk012_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 96 12 12 chunk012_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 84 12 24 chunk012_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 72 12 36 chunk012_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 60 12 48 chunk012_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 48 12 60 chunk012_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 36 12 72 chunk012_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 24 12 84 chunk012_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 12 12 96 chunk012_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 12 0 12 108 chunk012_00 h01
  exact h00
theorem chunk013_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 0 12 = some ⟨-6971251247613982427603364276615097022,-878864009513575896887726586253482067⟩ := by decide +kernel
theorem chunk013_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 12 12 = some ⟨-33211970459636571747552745898332029164,-7508184463553800496668976089015734948⟩ := by decide +kernel
theorem chunk013_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 24 12 = some ⟨-56755843525607220891787504909550543021,-13106385489773361217138891853614948873⟩ := by decide +kernel
theorem chunk013_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 36 12 = some ⟨-58224334285724972417087758541913061330,-12301523531598298439686177265552227723⟩ := by decide +kernel
theorem chunk013_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 48 12 = some ⟨-41048548208895987203607055689817206399,-7536422340809940552837935288322683284⟩ := by decide +kernel
theorem chunk013_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 60 12 = some ⟨-21375664329969542725900835619811620991,-3393298814553030041923440013299230850⟩ := by decide +kernel
theorem chunk013_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 72 12 = some ⟨-8540041170978551676304368906682618542,-1187318256497409758156712173447174522⟩ := by decide +kernel
theorem chunk013_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 84 12 = some ⟨-2705240932692373762686346849880450739,-328516848472665749433432354529801255⟩ := by decide +kernel
theorem chunk013_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 96 12 = some ⟨-687868182298718803222605282116336231,-74617025373807730726569968295928616⟩ := by decide +kernel
theorem chunk013_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 108 12 = some ⟨-143176967965098580856741366249385199,-13871942416310345339664273688334315⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk013_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 96 12 12 chunk013_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 84 12 24 chunk013_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 72 12 36 chunk013_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 60 12 48 chunk013_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 48 12 60 chunk013_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 36 12 72 chunk013_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 24 12 84 chunk013_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 12 12 96 chunk013_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 13 0 12 108 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
