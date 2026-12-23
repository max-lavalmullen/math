import MathProofs.SequentialBendSegA1900B2000Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1900B2000
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 0 12 = some ⟨-281924831754125807216302941050258317609,38764706829526466170462909214439963619⟩ := by decide +kernel
theorem chunk028_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 12 12 = some ⟨-466922369513384254504039438155794768470,-95108818926857960641345607213244117341⟩ := by decide +kernel
theorem chunk028_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 24 12 = some ⟨-164099877146097538199272081274849617618,-62922419025474538815959360915530804433⟩ := by decide +kernel
theorem chunk028_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 36 12 = some ⟨-18393517021139192920729339912699904808,-4410942480239780922682644007736113829⟩ := by decide +kernel
theorem chunk028_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 48 12 = some ⟨-236461367653849912715612740822584241,585634916199230182363878804277819303⟩ := by decide +kernel
theorem chunk028_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 28 60 12 = some ⟨12900147184236204049469453234816209,95101428829988618119965856766823690⟩ := by decide +kernel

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
theorem chunk029_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 0 12 = some ⟨-291837574092986081242688239797686725604,59580379795190817525511393302774973362⟩ := by decide +kernel
theorem chunk029_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 12 12 = some ⟨-471539455317737752531474806271748913757,-81125981074645438355155725827036906109⟩ := by decide +kernel
theorem chunk029_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 24 12 = some ⟨-174813838637366713447111549679050638165,-67075468792863327432284048676100579394⟩ := by decide +kernel
theorem chunk029_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 36 12 = some ⟨-20194179168631753230001462192413817395,-5455818950598253752039265367056330001⟩ := by decide +kernel
theorem chunk029_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 48 12 = some ⟨-313220071906733767735951947612309909,441235609491243956368948894870978696⟩ := by decide +kernel
theorem chunk029_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 29 60 12 = some ⟨11625907752173542404900930848637309,86994975793079134266915102913419645⟩ := by decide +kernel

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

end MathProofs.SequentialRobustLearning.RiskShortA1900B2000
