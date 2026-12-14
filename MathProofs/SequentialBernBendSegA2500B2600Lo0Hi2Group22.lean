import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 0 12 = some ⟨-34533504119089441107540478645971388830,-7186755790690239088775164246853535593⟩ := by decide +kernel
theorem chunk044_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 12 12 = some ⟨-133702585327190144438492246334363341150,-44321607016773719151543201941541005822⟩ := by decide +kernel
theorem chunk044_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 24 12 = some ⟨-146254854974675659536524764423526373988,-64412803835742812190747760744651540297⟩ := by decide +kernel
theorem chunk044_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 36 12 = some ⟨-88013745652221953280301360575258260212,-48628847321884244790886076613449704712⟩ := by decide +kernel
theorem chunk044_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 48 12 = some ⟨-36289359060527197695248194541516645536,-20993080351853906409247695172340367993⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk044_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 36 12 12 chunk044_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 24 12 24 chunk044_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 12 12 36 chunk044_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 44 0 12 48 chunk044_00 h01
  exact h00
theorem chunk045_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 0 12 = some ⟨-35869600247546255558935116650593835065,-7334773454943112146162251630547889475⟩ := by decide +kernel
theorem chunk045_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 12 12 = some ⟨-137191789326606292744079314516175136115,-44834197957188941098182372045586167552⟩ := by decide +kernel
theorem chunk045_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 24 12 = some ⟨-149029717424265648605515970932370906606,-65069068202449569569979570926890992821⟩ := by decide +kernel
theorem chunk045_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 36 12 = some ⟨-90116180037409021820162882343587454300,-49777275029526442178129663634930381209⟩ := by decide +kernel
theorem chunk045_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 48 12 = some ⟨-37312977531110673749828381348324694132,-22105100822110682351302510346867635751⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk045_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 36 12 12 chunk045_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 24 12 24 chunk045_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 12 12 36 chunk045_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 45 0 12 48 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
