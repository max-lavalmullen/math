import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 0 12 = some ⟨4804188713550613701475519908345283976,13991653406234142561759133288720844230⟩ := by decide +kernel
theorem chunk026_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 12 12 = some ⟨32359208549790164500569133304939778168,64679925139848571428332843835885601732⟩ := by decide +kernel
theorem chunk026_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 24 12 = some ⟨63972537720175223372412509215453371501,103579826013956569241380683736889448047⟩ := by decide +kernel
theorem chunk026_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 36 12 = some ⟨75647449227177294303980433349171986932,105677610176094091061853117024593604895⟩ := by decide +kernel
theorem chunk026_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 48 12 = some ⟨63677770619338392682375655892295413946,85616049339550289112941657407857737433⟩ := by decide +kernel
theorem chunk026_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 60 12 = some ⟨41833947311208383499791253149692737742,58559271577522914419867106457643265752⟩ := by decide +kernel
theorem chunk026_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 72 12 = some ⟨22903757035173948998521113917345538374,34112974714897008022217445184988445996⟩ := by decide +kernel
theorem chunk026_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 84 12 = some ⟨10690294910370238615550852585449833183,17153478311539902693323817292050161638⟩ := by decide +kernel
theorem chunk026_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 96 12 = some ⟨4317141475242495270041334307135433427,7494340938214978607699360683953030226⟩ := by decide +kernel
theorem chunk026_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 108 12 = some ⟨1521288339376849579343826470701683796,2868380314463875444350283390067434814⟩ := by decide +kernel
theorem chunk026_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 120 12 = some ⟨469699694996570484618776890149360024,963488567459908780815669367372964600⟩ := by decide +kernel
theorem chunk026_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 132 12 = some ⟨127753225107538817000344632528874644,285366918003983689957357549317714014⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk026_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 120 12 12 chunk026_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 108 12 24 chunk026_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 96 12 36 chunk026_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 84 12 48 chunk026_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 72 12 60 chunk026_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 60 12 72 chunk026_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 48 12 84 chunk026_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 36 12 96 chunk026_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 24 12 108 chunk026_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 12 12 120 chunk026_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 26 0 12 132 chunk026_00 h01
  exact h00
theorem chunk027_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 0 12 = some ⟨5043071057183003481060976910619731326,14684981940929552287408528194252044348⟩ := by decide +kernel
theorem chunk027_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 12 12 = some ⟨33952998770089959424439933875153261305,67502318727526172267727473036135356374⟩ := by decide +kernel
theorem chunk027_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 24 12 = some ⟨66456742623165833230446152793375477324,107144610236454797121491328035249143846⟩ := by decide +kernel
theorem chunk027_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 36 12 = some ⟨78082143040593669223630453972614785187,108494115674970056833708068354912655204⟩ := by decide +kernel
theorem chunk027_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 48 12 = some ⟨65746547346637347909769045485867573817,86730839410366867994455724257504052579⟩ := by decide +kernel
theorem chunk027_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 60 12 = some ⟨42836092986909950353638504302543154523,59280442462414483403293927649317746008⟩ := by decide +kernel
theorem chunk027_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 72 12 = some ⟨23325196083837832655638435925726916762,34448880650505968176124708427648099516⟩ := by decide +kernel
theorem chunk027_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 84 12 = some ⟨10820901404019510777932632794202928623,17258547575435621673852818914373837116⟩ := by decide +kernel
theorem chunk027_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 96 12 = some ⟨4343826516938617054042241215136712425,7519354349986655717634319299687746780⟩ := by decide +kernel
theorem chunk027_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 108 12 = some ⟨1518838946144943737359206922550123462,2863799992442067270689060799091762556⟩ := by decide +kernel
theorem chunk027_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 120 12 = some ⟨465894617051481977533524262412398182,958174586647620362726346073602946769⟩ := by decide +kernel
theorem chunk027_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 132 12 = some ⟨125986616610574307450476520097955982,282202717989087722529758121452535187⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk027_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 120 12 12 chunk027_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 108 12 24 chunk027_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 96 12 36 chunk027_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 84 12 48 chunk027_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 72 12 60 chunk027_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 60 12 72 chunk027_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 48 12 84 chunk027_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 36 12 96 chunk027_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 24 12 108 chunk027_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 12 12 120 chunk027_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 27 0 12 132 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
