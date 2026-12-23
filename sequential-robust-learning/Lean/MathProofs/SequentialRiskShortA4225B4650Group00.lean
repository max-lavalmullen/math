import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk000_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 0 12 = some ⟨0,244464981905200178514959182936458480⟩ := by decide +kernel
theorem chunk000_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 12 12 = some ⟨0,509822876987336487991559018801377850⟩ := by decide +kernel
theorem chunk000_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 24 12 = some ⟨0,167649032318976208885787565243613808⟩ := by decide +kernel
theorem chunk000_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 36 12 = some ⟨0,12699654513418415540818839498143831⟩ := by decide +kernel
theorem chunk000_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 48 12 = some ⟨0,261689351170368472155746718354909⟩ := by decide +kernel
theorem chunk000_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 60 12 = some ⟨0,1495823102647985836594376457020⟩ := by decide +kernel
theorem chunk000_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 72 12 = some ⟨0,2442148139364903750072875958⟩ := by decide +kernel
theorem chunk000_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 84 12 = some ⟨0,1150944646039639605129283⟩ := by decide +kernel
theorem chunk000_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 96 12 = some ⟨0,158671256964750999665⟩ := by decide +kernel
theorem chunk000_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 108 12 = some ⟨0,6421239917773742⟩ := by decide +kernel

theorem row000 : row 0 = some (R 0) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk000_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 96 12 12 chunk000_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 84 12 24 chunk000_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 72 12 36 chunk000_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 60 12 48 chunk000_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 48 12 60 chunk000_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 36 12 72 chunk000_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 24 12 84 chunk000_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 12 12 96 chunk000_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 0 0 12 108 chunk000_00 h01
  exact h00
theorem chunk001_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 0 12 = some ⟨7582989316800282641151030953832465,1491753988473789705487642894156970020⟩ := by decide +kernel
theorem chunk001_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 12 12 = some ⟨34253327897264508814738012831401587,3026356971786752383713870269101103708⟩ := by decide +kernel
theorem chunk001_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 24 12 = some ⟨11011014035102890437167578377852495,902246261635051898514691446808927112⟩ := by decide +kernel
theorem chunk001_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 36 12 = some ⟨771846052206352339279701887088442,61811309534871394997034630162237117⟩ := by decide +kernel
theorem chunk001_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 48 12 = some ⟨13710200959518718439001384995632,1124340996876981458381151580782433⟩ := by decide +kernel
theorem chunk001_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 60 12 = some ⟨68828551949791177020749415159,5690761140827834261706451607105⟩ := by decide +kernel
theorem chunk001_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 72 12 = some ⟨93638589059084557865153277,8321901172440400062053496343⟩ := by decide +kernel
theorem chunk001_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 84 12 = some ⟨37726933238279295904452,3576296240154001750014914⟩ := by decide +kernel
theorem chunk001_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 96 12 = some ⟨4313484605199177212,458551187191428522421⟩ := by decide +kernel
theorem chunk001_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 108 12 = some ⟨139691103699800,17492162040054573⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk001_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 96 12 12 chunk001_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 84 12 24 chunk001_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 72 12 36 chunk001_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 60 12 48 chunk001_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 48 12 60 chunk001_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 36 12 72 chunk001_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 24 12 84 chunk001_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 12 12 96 chunk001_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 1 0 12 108 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
