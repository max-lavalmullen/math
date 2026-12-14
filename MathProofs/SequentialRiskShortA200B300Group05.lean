import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 0 8 = some ⟨728862116810389900414270341018313585,33308156978676865730164468541114789771⟩ := by decide +kernel
theorem chunk010_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 8 8 = some ⟨4407016607725115986657559600465082802,56878150942298172194040135039783845517⟩ := by decide +kernel
theorem chunk010_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 16 8 = some ⟨1020611515164540968433378229283909611,8927964254573312879544877311793990489⟩ := by decide +kernel
theorem chunk010_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 24 8 = some ⟨20816231620997542234327076189854262,223559773714412325423031749061195213⟩ := by decide +kernel
theorem chunk010_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 32 8 = some ⟨74592692498175666936734422315218,1285960428626216347453705239187291⟩ := by decide +kernel
theorem chunk010_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 40 8 = some ⟨62099352493191283883049341157,1902454079477191381749314457343⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk010_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 32 8 8 chunk010_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 24 8 16 chunk010_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 16 8 24 chunk010_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 8 8 32 chunk010_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 10 0 8 40 chunk010_00 h01
  exact h00
theorem chunk011_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 0 8 = some ⟨327239595906359366989835236817820954,32541503449850586594482758837319918778⟩ := by decide +kernel
theorem chunk011_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 8 8 = some ⟨3725478594016173910949230965963720192,60627961847005016805522909925280057946⟩ := by decide +kernel
theorem chunk011_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 16 8 = some ⟨1004391674561876246239956561504345272,9376272716975246279848127685716584633⟩ := by decide +kernel
theorem chunk011_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 24 8 = some ⟨19582071639770311679692959649887942,223909180063164041073142722876363792⟩ := by decide +kernel
theorem chunk011_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 32 8 = some ⟨62517774114169085836238596233461,1222451027482310129105804069251514⟩ := by decide +kernel
theorem chunk011_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 40 8 = some ⟨45499039219287890909312873294,1746320872186204680278999403612⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk011_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 32 8 8 chunk011_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 24 8 16 chunk011_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 16 8 24 chunk011_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 8 8 32 chunk011_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 11 0 8 40 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
