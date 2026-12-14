import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 0 12 = some ⟨-2054115909928589676474641774389877266,8556042179859594942794193577786482820⟩ := by decide +kernel
theorem chunk010_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 12 12 = some ⟨-8728980004731211936212331828442409806,27347959265347878430490865891674164912⟩ := by decide +kernel
theorem chunk010_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 24 12 = some ⟨-13856658426272512669527444511548784349,23652860097484510671778940021590915466⟩ := by decide +kernel
theorem chunk010_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 36 12 = some ⟨-6356548855352804515643586813760622493,10276727671119877604165122412052322039⟩ := by decide +kernel
theorem chunk010_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 48 12 = some ⟨-811055595207110154604044741610421869,3650147381838224367271216676686570308⟩ := by decide +kernel
theorem chunk010_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 60 12 = some ⟨15193244123721744375576442307336883,952851008037827196144535115029976115⟩ := by decide +kernel
theorem chunk010_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 72 12 = some ⟨14125189831206873862624538917799972,171112204256899867195358886640055716⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk010_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 60 12 12 chunk010_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 48 12 24 chunk010_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 36 12 36 chunk010_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 24 12 48 chunk010_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 12 12 60 chunk010_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 10 0 12 72 chunk010_00 h01
  exact h00
theorem chunk011_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 0 12 = some ⟨-5113061041498621071240800152695776962,9578746036859239802030797196791289748⟩ := by decide +kernel
theorem chunk011_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 12 12 = some ⟨-20177473588766593374761024347647714447,27561372458630229569719877626815522312⟩ := by decide +kernel
theorem chunk011_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 24 12 = some ⟨-24360012466112013231566190367355193510,21294509064940419571351437364760092861⟩ := by decide +kernel
theorem chunk011_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 36 12 = some ⟨-9653336222277612711761473728974880059,8779595687487782687073660771786469340⟩ := by decide +kernel
theorem chunk011_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 48 12 = some ⟨-1130434396524888951187175221931968763,3418638726641001945779568097734243428⟩ := by decide +kernel
theorem chunk011_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 60 12 = some ⟨20549420859071244568596434753722702,965716797961771447448644960162347308⟩ := by decide +kernel
theorem chunk011_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 72 12 = some ⟨17106571745934158713386202534943463,176766492359608433716246470256372671⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk011_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 60 12 12 chunk011_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 48 12 24 chunk011_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 36 12 36 chunk011_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 24 12 48 chunk011_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 12 12 60 chunk011_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 11 0 12 72 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
