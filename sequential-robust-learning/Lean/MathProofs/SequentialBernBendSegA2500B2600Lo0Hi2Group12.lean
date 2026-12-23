import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 0 12 = some ⟨-2872446439432696739771142950491811559,2036013252137718121591794522374883108⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 12 12 = some ⟨-12516976786680211989308389133843703794,4130631385701982986631081916409931643⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 24 12 = some ⟨-21829566167297037630280788019125416962,672442427039930433859912486716754685⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 36 12 = some ⟨-19770169002822639614153656249264027782,-1701089752621842264526098293779520754⟩ := by decide +kernel
theorem chunk024_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 48 12 = some ⟨-9960588447047898751598099969832975116,-747529159167570712999946358803091130⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk024_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 36 12 12 chunk024_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 24 12 24 chunk024_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 12 12 36 chunk024_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 24 0 12 48 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 0 12 = some ⟨-3788346514051887505231603469849383588,1881400928233992211327441371741411577⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 12 12 = some ⟨-16504715830773295419975183423400592208,2589837320813565326861996808646902139⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 24 12 = some ⟨-27163478032196775869405105792515043441,-1988386082779278698856590468310739092⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 36 12 = some ⟨-23541040623721401801054140673999639642,-3770025135393528969861903899577736988⟩ := by decide +kernel
theorem chunk025_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 48 12 = some ⟨-11502198879972275737213119653665534232,-1655443213424913867009318105641741478⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk025_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 36 12 12 chunk025_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 24 12 24 chunk025_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 12 12 36 chunk025_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 25 0 12 48 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
