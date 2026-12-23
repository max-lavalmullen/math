import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk016_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 0 12 = some ⟨21486602861424628810822425935733338372,64689253620655051343193725018961249017⟩ := by decide +kernel
theorem chunk016_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 12 12 = some ⟨64210652648394644817485695342302712333,115779093587670497028519134660466414366⟩ := by decide +kernel
theorem chunk016_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 24 12 = some ⟨34328746634175003329785027958646962409,55743098502342405209041332176083192029⟩ := by decide +kernel
theorem chunk016_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 36 12 = some ⟨6012518652405383482756002764801385379,13504622051041041045686751167928760429⟩ := by decide +kernel
theorem chunk016_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 48 12 = some ⟨470856574278812620767513314809311802,1532477634033378019688857125868556197⟩ := by decide +kernel

theorem row016 : row 16 = some (R 16) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk016_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 36 12 12 chunk016_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 24 12 24 chunk016_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 12 12 36 chunk016_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 16 0 12 48 chunk016_00 h01
  exact h00
theorem chunk017_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 0 12 = some ⟨20578148398733777109847507198552275503,62246056321225779275368057786431918914⟩ := by decide +kernel
theorem chunk017_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 12 12 = some ⟨60683573237368987839610977570211781921,112435378626588994924377893921528157567⟩ := by decide +kernel
theorem chunk017_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 24 12 = some ⟨33015623808707727475408570183255341762,54372815221564732040615237192045311193⟩ := by decide +kernel
theorem chunk017_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 36 12 = some ⟨5856130522341575817589247141007804510,12979257784953566439363980978173555848⟩ := by decide +kernel
theorem chunk017_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 48 12 = some ⟨452672292233608113487066428136832730,1462145482917248946961657968994684304⟩ := by decide +kernel

theorem row017 : row 17 = some (R 17) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk017_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 36 12 12 chunk017_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 24 12 24 chunk017_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 12 12 36 chunk017_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 17 0 12 48 chunk017_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
