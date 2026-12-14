import MathProofs.SequentialRiskShortA200B300Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 0 8 = some ⟨0,19320461939643841627489208644714920270⟩ := by decide +kernel
theorem chunk014_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 8 8 = some ⟨1299716292267113650767728574494695628,60375298672295602208889113866264456456⟩ := by decide +kernel
theorem chunk014_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 16 8 = some ⟨804442245092824203072297767137766051,10063707933116567140492415065869558531⟩ := by decide +kernel
theorem chunk014_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 24 8 = some ⟨13758288860107227592230387237559517,213183830389745169157708147945560538⟩ := by decide +kernel
theorem chunk014_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 32 8 = some ⟨34133500137226228154911302273280,1042263410210356027612404098483774⟩ := by decide +kernel
theorem chunk014_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 40 8 = some ⟨19778969076501595785200841964,1319391950632015555610645306598⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk014_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 32 8 8 chunk014_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 24 8 16 chunk014_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 16 8 24 chunk014_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 8 8 32 chunk014_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 14 0 8 40 chunk014_00 h01
  exact h00
theorem chunk015_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 0 8 = some ⟨0,15924967503529649963426994726058517560⟩ := by decide +kernel
theorem chunk015_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 8 8 = some ⟨780980401506877924787352614124984157,57986694316712674038633441021891589914⟩ := by decide +kernel
theorem chunk015_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 16 8 = some ⟨697293902066105510430433704503518661,10286865134094996573351845376217438864⟩ := by decide +kernel
theorem chunk015_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 24 8 = some ⟨11772017619782122197411215546081793,210638600100565343764305492311437750⟩ := by decide +kernel
theorem chunk015_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 32 8 = some ⟨26990652312590777446535387009292,992145069159589505715853208304892⟩ := by decide +kernel
theorem chunk015_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 40 8 = some ⟨14745906956957296386298567899,1206722743971100786118858856774⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk015_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 32 8 8 chunk015_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 24 8 16 chunk015_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 16 8 24 chunk015_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 8 8 32 chunk015_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 7 16 48 15 0 8 40 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA200B300
