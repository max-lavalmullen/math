import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 0 12 = some ⟨20443535222478532660639184676148182530,69768405068915454654997010809514592970⟩ := by decide +kernel
theorem chunk020_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 12 12 = some ⟨37633275128168370259949463410263477147,77786956332245621809783820197205363917⟩ := by decide +kernel
theorem chunk020_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 24 12 = some ⟨7743510675300676447625670536992453887,16188090768688348294097145097540946946⟩ := by decide +kernel
theorem chunk020_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 36 12 = some ⟨265680334428647454037496342255490478,1029219090744565542455735236776920084⟩ := by decide +kernel
theorem chunk020_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 48 12 = some ⟨2466621538355275742434159226234531,17147110851887143143920042039152531⟩ := by decide +kernel
theorem chunk020_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 60 12 = some ⟨6688410333341438741846592235076,82761437128326258918487732423269⟩ := by decide +kernel
theorem chunk020_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 72 12 = some ⟨5503441796583881025794869953,122793605844641949351760698920⟩ := by decide +kernel
theorem chunk020_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 84 12 = some ⟨1380208328485891164854265,54707999452493185365833365⟩ := by decide +kernel
theorem chunk020_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 96 12 = some ⟨105840414326464164084,7348048340143597165916⟩ := by decide +kernel
theorem chunk020_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 108 12 = some ⟨2398928325554350,299591670177820594⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk020_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 96 12 12 chunk020_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 84 12 24 chunk020_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 72 12 36 chunk020_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 60 12 48 chunk020_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 48 12 60 chunk020_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 36 12 72 chunk020_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 24 12 84 chunk020_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 12 12 96 chunk020_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 20 0 12 108 chunk020_00 h01
  exact h00
theorem chunk021_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 0 12 = some ⟨18064270367138578708914449475722255360,63750462641595872488334162556739943671⟩ := by decide +kernel
theorem chunk021_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 12 12 = some ⟨33732321974021810673001629565929025679,73931480657655296106299218943561801178⟩ := by decide +kernel
theorem chunk021_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 24 12 = some ⟨7270365137830941968183901303620741662,15088673100396911756980405557615441281⟩ := by decide +kernel
theorem chunk021_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 36 12 = some ⟨248653395076421163473122201325165513,941254741362481825795821364902265283⟩ := by decide +kernel
theorem chunk021_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 48 12 = some ⟨2290589259084359229269289545901623,15792925589232758686687113483841450⟩ := by decide +kernel
theorem chunk021_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 60 12 = some ⟨6194176997579159501147543595543,76264402350496138799193174118384⟩ := by decide +kernel
theorem chunk021_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 72 12 = some ⟨5035783028863292233532770162,112916081421449849482957228248⟩ := by decide +kernel
theorem chunk021_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 84 12 = some ⟨1262874634658643730814661,50196187651010565268923489⟩ := by decide +kernel
theorem chunk021_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 96 12 = some ⟨94481524119315756245,6861358648595319713723⟩ := by decide +kernel
theorem chunk021_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 108 12 = some ⟨2179260002366810,279891941748061146⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk021_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 96 12 12 chunk021_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 84 12 24 chunk021_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 72 12 36 chunk021_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 60 12 48 chunk021_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 48 12 60 chunk021_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 36 12 72 chunk021_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 24 12 84 chunk021_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 12 12 96 chunk021_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 21 0 12 108 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
