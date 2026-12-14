import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 0 12 = some ⟨4169893012643151238963116647633586058,14029538617804236206382364737046668606⟩ := by decide +kernel
theorem chunk010_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 12 12 = some ⟨19824084740469708599547697549188324449,46298688200807923299788034598496381157⟩ := by decide +kernel
theorem chunk010_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 24 12 = some ⟨18959454654681922203398506580918508844,40840781786301675773966967330085288402⟩ := by decide +kernel
theorem chunk010_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 36 12 = some ⟨7792546137451939821511540574575132515,16849948795897288509070418133773004762⟩ := by decide +kernel
theorem chunk010_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 48 12 = some ⟨1697831535548527015298692097887426511,3926895584047217503249988944610793633⟩ := by decide +kernel
theorem chunk010_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 60 12 = some ⟨214219324288980320676491035993434194,554523776976010664643942305148035579⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk010_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 48 12 12 chunk010_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 36 12 24 chunk010_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 24 12 36 chunk010_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 12 12 48 chunk010_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 10 0 12 60 chunk010_00 h01
  exact h00
theorem chunk011_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 0 12 = some ⟨5350589491548306193573158669598069306,17192829378318742244750799889791831468⟩ := by decide +kernel
theorem chunk011_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 12 12 = some ⟨25103616539161111048335410011483126783,54500731491832834159883561572394365484⟩ := by decide +kernel
theorem chunk011_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 24 12 = some ⟨23253827557701182961896858995586551061,46715812076662731256112215865024207911⟩ := by decide +kernel
theorem chunk011_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 36 12 = some ⟨9241827845230123039400075410126455871,18901869166463213861378945804057483669⟩ := by decide +kernel
theorem chunk011_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 48 12 = some ⟨1952889495898191547821691243154485218,4350951968670633078215392135514154642⟩ := by decide +kernel
theorem chunk011_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 60 12 = some ⟨241001834023289815868216765152768467,609180091975633811055054444103629292⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk011_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 48 12 12 chunk011_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 36 12 24 chunk011_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 24 12 36 chunk011_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 12 12 48 chunk011_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 11 0 12 60 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
