import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 0 12 = some ⟨-30706144608867230432323035536446273061,23148137445514410004322948761399760454⟩ := by decide +kernel
theorem chunk026_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 12 12 = some ⟨-76841415754196753572174387308576178462,39839826753770247266152345885629161212⟩ := by decide +kernel
theorem chunk026_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 24 12 = some ⟨-69456100196389201115621359780278271884,-7696986144490912612559405973854497505⟩ := by decide +kernel
theorem chunk026_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 36 12 = some ⟨-32843454896586968829519651448333668878,-9963117003175060901574724351503761265⟩ := by decide +kernel
theorem chunk026_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 48 12 = some ⟨-6888640694712804854491212231869715036,-2018002140772965559003713818436963636⟩ := by decide +kernel
theorem chunk026_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 60 12 = some ⟨-745843541624561760928395226245306789,-190718141255127687145876473628530988⟩ := by decide +kernel
theorem chunk026_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 72 12 = some ⟨-48741344985109933911090389875341526,-10688008364198800110895496824646850⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk026_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 60 12 12 chunk026_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 48 12 24 chunk026_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 36 12 36 chunk026_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 24 12 48 chunk026_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 12 12 60 chunk026_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 26 0 12 72 chunk026_00 h01
  exact h00
theorem chunk027_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 0 12 = some ⟨-26345199343440080306431371041031688412,35771646821039398719694693842036602862⟩ := by decide +kernel
theorem chunk027_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 12 12 = some ⟨-59580449224001317658532562232240295828,71747325215363368125999513525869762236⟩ := by decide +kernel
theorem chunk027_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 24 12 = some ⟨-58741960787086451979662950715527394687,4516068893345127680387690203166609645⟩ := by decide +kernel
theorem chunk027_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 36 12 = some ⟨-31734601605900487644754307403960401723,-9190883733720180569600298492805775975⟩ := by decide +kernel
theorem chunk027_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 48 12 = some ⟨-6813055489443287911890352411625789419,-1969195174794518048266789798175742455⟩ := by decide +kernel
theorem chunk027_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 60 12 = some ⟨-722435334091049321226225399085815417,-182321222769262337030492485715005531⟩ := by decide +kernel
theorem chunk027_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 72 12 = some ⟨-45536769369960835901644525197825500,-9833204815131300794625777746298600⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk027_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 60 12 12 chunk027_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 48 12 24 chunk027_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 36 12 36 chunk027_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 24 12 48 chunk027_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 12 12 60 chunk027_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 27 0 12 72 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
