import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 0 12 = some ⟨-160150742296895312380710536601778636462,967933424981160097163567364138363809⟩ := by decide +kernel
theorem chunk022_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 12 12 = some ⟨-327853101151702445425165529928143096137,-81267473108257094773866043935929058647⟩ := by decide +kernel
theorem chunk022_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 24 12 = some ⟨-118591390592082016709734550452142918774,-22678621010185378217886268700475719980⟩ := by decide +kernel
theorem chunk022_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 36 12 = some ⟨-13860593946135118331939745516526637242,3263664066502922121808492674308483323⟩ := by decide +kernel
theorem chunk022_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 48 12 = some ⟨-424754709762611419160140230599793775,1485535533681124113885215256346986568⟩ := by decide +kernel
theorem chunk022_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 60 12 = some ⟨8650980732100287535286757034578058,147167570956873299199934760338415212⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk022_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 48 12 12 chunk022_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 36 12 24 chunk022_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 24 12 36 chunk022_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 12 12 48 chunk022_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 22 0 12 60 chunk022_00 h01
  exact h00
theorem chunk023_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 0 12 = some ⟨-186300740867721657174007117321775969653,-1132668709332596996603089755858864210⟩ := by decide +kernel
theorem chunk023_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 12 12 = some ⟨-370387466009922337734647273730907348627,-95532663201442812297893845813112668746⟩ := by decide +kernel
theorem chunk023_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 24 12 = some ⟨-127463439206907033620635718099341513056,-30125161652668140174775733849532618299⟩ := by decide +kernel
theorem chunk023_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 36 12 = some ⟨-14085795523357923987857353569233041135,2106731504751492425996812793094601097⟩ := by decide +kernel
theorem chunk023_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 48 12 = some ⟨-343455325214589944937954857282309653,1367077039002193761684234922648171544⟩ := by decide +kernel
theorem chunk023_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 60 12 = some ⟨10536318827789614362416136010992083,136237739454825721211229804612634856⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk023_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 48 12 12 chunk023_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 36 12 24 chunk023_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 24 12 36 chunk023_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 12 12 48 chunk023_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 23 0 12 60 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
