import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 0 12 = some ⟨-252420327143570631598078972035056,15396108710159026140962475236041098⟩ := by decide +kernel
theorem chunk000_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 12 12 = some ⟨-972120978252784690374746945444586,68464491945555798689385933501657533⟩ := by decide +kernel
theorem chunk000_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 24 12 = some ⟨-1242064686557921840406504681380343,83308302832690179032067746229316136⟩ := by decide +kernel
theorem chunk000_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 36 12 = some ⟨-1118740928846210573511613457758764,48382510912085216975342284482703190⟩ := by decide +kernel
theorem chunk000_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 48 12 = some ⟨-532086849542721309686493613140128,15691860173461064665016920580426238⟩ := by decide +kernel
theorem chunk000_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 60 12 = some ⟨-137611714841110691623286795405670,3017561454476259481087530078138798⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk000_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 48 12 12 chunk000_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 36 12 24 chunk000_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 24 12 36 chunk000_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 12 12 48 chunk000_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 0 0 12 60 chunk000_00 h01
  exact h00
theorem chunk001_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 0 12 = some ⟨8592940260802095023856879084091378,122662921344476043718807169770786171⟩ := by decide +kernel
theorem chunk001_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 12 12 = some ⟨42356951775479762945441725523345773,550819357344855088045842779630202118⟩ := by decide +kernel
theorem chunk001_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 24 12 = some ⟨46529416357332749422326846927791527,679806696366222697606597727529533470⟩ := by decide +kernel
theorem chunk001_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 36 12 = some ⟨20638941459604316823867013879084707,402256427942805559408762420836982841⟩ := by decide +kernel
theorem chunk001_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 48 12 = some ⟨4636677006444221337593241749340763,132660165128368897654628791381914593⟩ := by decide +kernel
theorem chunk001_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 60 12 = some ⟨546292207517339822198318445064287,25942018814444638225450498063094808⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk001_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 48 12 12 chunk001_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 36 12 24 chunk001_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 24 12 36 chunk001_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 12 12 48 chunk001_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 1 0 12 60 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
