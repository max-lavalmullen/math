import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk032_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 0 12 = some ⟨6047697193007660478596048569798026680,17645444083353099914785909559776254106⟩ := by decide +kernel
theorem chunk032_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 12 12 = some ⟨39386189016756329568707802938198631738,78141360721312216366053460522718121146⟩ := by decide +kernel
theorem chunk032_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 24 12 = some ⟨74470728841356053335106092196933214738,119036776511607364670851785884272279894⟩ := by decide +kernel
theorem chunk032_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 36 12 = some ⟨84630220232910316200187459191545609261,117914366666452583827976955416811398641⟩ := by decide +kernel
theorem chunk032_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 48 12 = some ⟨71306168681772945654048382071186701625,90936449835860048322005546611814652790⟩ := by decide +kernel
theorem chunk032_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 60 12 = some ⟨46370624734383684790349754088753540472,60586688982870495763246096390178158197⟩ := by decide +kernel
theorem chunk032_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 72 12 = some ⟨24643151596010600823738683289271591746,34994112751022446985399981910506048829⟩ := by decide +kernel
theorem chunk032_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 84 12 = some ⟨11139379906438759211883059724267043105,17438390968916765980366895759243402565⟩ := by decide +kernel
theorem chunk032_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 96 12 = some ⟨4346664994075976937621826030754488146,7467463950817608760791834082487192800⟩ := by decide +kernel
theorem chunk032_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 108 12 = some ⟨1473001962901073271888240892054487809,2783751547878723276920738654489648239⟩ := by decide +kernel
theorem chunk032_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 120 12 = some ⟨437768151227858729553439485888307646,908253520209656319757209392743028515⟩ := by decide +kernel
theorem chunk032_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 132 12 = some ⟨114661055005975166883613479566716963,260829502626678465521425960919222779⟩ := by decide +kernel

theorem row032 : row 32 = some (R 32) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk032_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 120 12 12 chunk032_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 108 12 24 chunk032_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 96 12 36 chunk032_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 84 12 48 chunk032_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 72 12 60 chunk032_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 60 12 72 chunk032_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 48 12 84 chunk032_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 36 12 96 chunk032_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 24 12 108 chunk032_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 12 12 120 chunk032_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 32 0 12 132 chunk032_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
