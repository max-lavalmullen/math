import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 0 12 = some ⟨-975058950836489003484561291594930894,21780012108572270522315178439800877⟩ := by decide +kernel
theorem chunk006_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 12 12 = some ⟨-4977335868695300390410810091193003026,-339632885062448727550206909931222928⟩ := by decide +kernel
theorem chunk006_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 24 12 = some ⟨-9375027895481437901251601972569254179,-829253318913569692184410659558886522⟩ := by decide +kernel
theorem chunk006_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 36 12 = some ⟨-10961106061891728468302280715263023050,-999037104696177708609878951898243385⟩ := by decide +kernel
theorem chunk006_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 48 12 = some ⟨-9237799142648436807685305223369901927,-811802413472284889152038242110175273⟩ := by decide +kernel
theorem chunk006_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 60 12 = some ⟨-5920064054777128314944571125923041161,-484509196173159365831848914627048250⟩ := by decide +kernel
theorem chunk006_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 72 12 = some ⟨-2999153438966438267991461726557630113,-223246549629977945042375918819463256⟩ := by decide +kernel
theorem chunk006_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 84 12 = some ⟨-1217576882389267081889295573208372828,-82574893967236336359604575939857735⟩ := by decide +kernel
theorem chunk006_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 96 12 = some ⟨-402498755131865735004935404618515425,-24528726010758931660880340194472209⟩ := by decide +kernel
theorem chunk006_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 108 12 = some ⟨-109124396977014577593694781557449275,-5947262575680500720337035541860104⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk006_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 96 12 12 chunk006_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 84 12 24 chunk006_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 72 12 36 chunk006_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 60 12 48 chunk006_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 48 12 60 chunk006_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 36 12 72 chunk006_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 24 12 84 chunk006_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 12 12 96 chunk006_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 6 0 12 108 chunk006_00 h01
  exact h00
theorem chunk007_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 0 12 = some ⟨-1422798848832092630567090534599403007,-16647464720918297524023700662646907⟩ := by decide +kernel
theorem chunk007_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 12 12 = some ⟨-7203984876692755470729650600336905903,-690348092404752767967495009479739706⟩ := by decide +kernel
theorem chunk007_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 24 12 = some ⟨-13415810910270595058807581674729655022,-1574154217740080414623778958737461601⟩ := by decide +kernel
theorem chunk007_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 36 12 = some ⟨-15518033009406808334565471901172205552,-1799527248737103792989123454781150384⟩ := by decide +kernel
theorem chunk007_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 48 12 = some ⟨-12788907028859867981054286018684097577,-1411536977344392249735151648518961623⟩ := by decide +kernel
theorem chunk007_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 60 12 = some ⟨-7999073528464265038391698650652808127,-801345082347009956787279038487201984⟩ := by decide +kernel
theorem chunk007_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 72 12 = some ⟨-3938614093351716308881446659206869797,-356241535834083409565023739703682109⟩ := by decide +kernel
theorem chunk007_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 84 12 = some ⟨-1550014761414706042443032146174292751,-125932713015188478066274398463145793⟩ := by decide +kernel
theorem chunk007_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 96 12 = some ⟨-494771412367301055459140551633683446,-35836033424898403019191164688473486⟩ := by decide +kernel
theorem chunk007_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 108 12 = some ⟨-129160050546177293220575851368203006,-8330132807668162959304179499847143⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk007_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 96 12 12 chunk007_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 84 12 24 chunk007_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 72 12 36 chunk007_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 60 12 48 chunk007_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 48 12 60 chunk007_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 36 12 72 chunk007_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 24 12 84 chunk007_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 12 12 96 chunk007_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 7 0 12 108 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
