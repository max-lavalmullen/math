import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 0 12 = some ⟨-38244686288694590955846798726004530022,-6055582246506014239141161345273124735⟩ := by decide +kernel
theorem chunk028_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 12 12 = some ⟨-69911221806238119193740700422209460377,-24882713335386584862506183699730406796⟩ := by decide +kernel
theorem chunk028_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 24 12 = some ⟨-20637668603754193395968873847190849282,-5922406774906920091013711302005152959⟩ := by decide +kernel
theorem chunk028_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 36 12 = some ⟨1424362368372662479140520878037205208,5442955463183479732303214266831649652⟩ := by decide +kernel
theorem chunk028_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 48 12 = some ⟨952835592239610325445498653468517430,2488630895484615004958041359394464278⟩ := by decide +kernel
theorem chunk028_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 60 12 = some ⟨134856420774635422407786884191916935,394676213677277461352624725710079101⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk028_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 48 12 12 chunk028_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 36 12 24 chunk028_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 24 12 36 chunk028_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 12 12 48 chunk028_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 28 0 12 60 chunk028_00 h01
  exact h00
theorem chunk029_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 0 12 = some ⟨-42068075344263357092352504232981646939,-8035912861731557394886256757038759408⟩ := by decide +kernel
theorem chunk029_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 12 12 = some ⟨-77791745446093459778299544570472319358,-30084017665516099526259124839286077156⟩ := by decide +kernel
theorem chunk029_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 24 12 = some ⟨-24958510602189153119461356053351734941,-8709541611301818368157594537737164879⟩ := by decide +kernel
theorem chunk029_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 36 12 = some ⟨690716190551672689264865913269912147,4435938074896536954510817467561886756⟩ := by decide +kernel
theorem chunk029_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 48 12 = some ⟨870038543723946281221979314764382437,2313436821573692143876231477268250749⟩ := by decide +kernel
theorem chunk029_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 60 12 = some ⟨126011216524779937325518801104953612,371255383079868016779352028675388029⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk029_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 48 12 12 chunk029_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 36 12 24 chunk029_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 24 12 36 chunk029_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 12 12 48 chunk029_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 29 0 12 60 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
