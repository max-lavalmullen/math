import MathProofs.SequentialRiskSegA3675B3950Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3675B3950
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 0 12 = some ⟨8073779091968922051309626631948576660,25967328672729196388261243217240714971⟩ := by decide +kernel
theorem chunk040_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 12 12 = some ⟨31391614714234001096913665421406592132,68941008037108587923635526179455692053⟩ := by decide +kernel
theorem chunk040_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 24 12 = some ⟨28407421937174100215836901037198168704,56202112217390837581794915360327239732⟩ := by decide +kernel
theorem chunk040_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 36 12 = some ⟨10477853876561956517756598911624727329,19200290994803291992271070878703521693⟩ := by decide +kernel
theorem chunk040_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 48 12 = some ⟨1819718702661308009273705918832704427,3289016421182072987044622777967686625⟩ := by decide +kernel
theorem chunk040_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 60 12 = some ⟨152460230054677812877867784845115314,363555846264732651635031797060172845⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk040_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 48 12 12 chunk040_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 36 12 24 chunk040_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 24 12 36 chunk040_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 12 12 48 chunk040_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 40 0 12 60 chunk040_00 h01
  exact h00
theorem chunk041_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 0 12 = some ⟨7211716016951487822945135462975211946,23612279806565144309236736847658803405⟩ := by decide +kernel
theorem chunk041_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 12 12 = some ⟨28502801404401508973753196267960136680,64393176577051239254488425155796994661⟩ := by decide +kernel
theorem chunk041_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 24 12 = some ⟨26326895577768246853592219716604308834,53875767227930019205875347222962081331⟩ := by decide +kernel
theorem chunk041_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 36 12 = some ⟨9740307700502212931854506364052826117,18514241945635377509548929961214293658⟩ := by decide +kernel
theorem chunk041_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 48 12 = some ⟨1697807967192430722387324295955759944,3091956517147863824206174637538357499⟩ := by decide +kernel
theorem chunk041_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 60 12 = some ⟨142670643171608393132550957952276546,337132968541365891087494776723025560⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk041_05
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 48 12 12 chunk041_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 36 12 24 chunk041_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 24 12 36 chunk041_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 12 12 48 chunk041_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 56 72 41 0 12 60 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3675B3950
