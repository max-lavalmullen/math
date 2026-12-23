import MathProofs.SequentialRiskSegA3950B4225Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3950B4225
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 0 12 = some ⟨5623504163696319769834749928899924992,21525565895565982216344334986628058794⟩ := by decide +kernel
theorem chunk026_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 12 12 = some ⟨19369687902436533730428774780028193281,53848937419298666168503767275014345374⟩ := by decide +kernel
theorem chunk026_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 24 12 = some ⟨12816625023065037858213424145326455910,33287360401984910116725924644790110793⟩ := by decide +kernel
theorem chunk026_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 36 12 = some ⟨2729133868315534117658281327653685650,6520709283128131956520441211533290392⟩ := by decide +kernel
theorem chunk026_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 48 12 = some ⟨210530784830209233732632812494442663,593502136666720282162569918503278018⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk026_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 36 12 12 chunk026_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 24 12 24 chunk026_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 12 12 36 chunk026_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 26 0 12 48 chunk026_00 h01
  exact h00
theorem chunk027_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 0 12 = some ⟨4462570096519295327505896423277117553,17770029351432897334720571676844966767⟩ := by decide +kernel
theorem chunk027_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 12 12 = some ⟨16049511349617354830945381892716873128,47237630372253693890892610528019022740⟩ := by decide +kernel
theorem chunk027_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 24 12 = some ⟨10942307339854107645091714260791227593,30337982695215293772691640998490459938⟩ := by decide +kernel
theorem chunk027_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 36 12 = some ⟨2332401572062918275740392444229922519,5920759243646118601555956562260281681⟩ := by decide +kernel
theorem chunk027_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 48 12 = some ⟨185431296937106929276336126743841434,510759693223094668779697034716984026⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h04 := chunk027_04
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 36 12 12 chunk027_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 24 12 24 chunk027_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 12 12 36 chunk027_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 36 60 27 0 12 48 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3950B4225
