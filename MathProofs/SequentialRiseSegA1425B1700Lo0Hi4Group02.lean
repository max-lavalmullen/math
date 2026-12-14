import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk004_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 0 12 = some ⟨-386529975204168231943203402407434770,45391925800337442766812250072195884⟩ := by decide +kernel
theorem chunk004_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 12 12 = some ⟨-1974443705554423972028358198719056763,15512188594777122667862599501142204⟩ := by decide +kernel
theorem chunk004_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 24 12 = some ⟨-3755600138666682978903612702306143081,-73878376639505531275271159606846079⟩ := by decide +kernel
theorem chunk004_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 36 12 = some ⟨-4499705827903304530597615864341714454,-113732115633779814407477624900188441⟩ := by decide +kernel
theorem chunk004_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 48 12 = some ⟨-3889751918478852460378708427265751623,-113969643714009859032752376141308363⟩ := by decide +kernel
theorem chunk004_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 60 12 = some ⟨-2603281099657154771495040849465509835,-75869283838143254759007823425661747⟩ := by decide +kernel
theorem chunk004_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 72 12 = some ⟨-1383700259207932548050167859574075646,-38348651782184820338961671869156823⟩ := by decide +kernel
theorem chunk004_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 84 12 = some ⟨-592828596552258522505726625433501449,-16146772464254153063120483027700379⟩ := by decide +kernel
theorem chunk004_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 96 12 = some ⟨-208183705328618091230834958826452600,-5173748756585522452485715602281143⟩ := by decide +kernel
theorem chunk004_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 108 12 = some ⟨-60399506485940421633272159735963634,-1382609895537122005889351365006712⟩ := by decide +kernel

theorem row004 : row 4 = some (R 4) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk004_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 96 12 12 chunk004_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 84 12 24 chunk004_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 72 12 36 chunk004_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 60 12 48 chunk004_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 48 12 60 chunk004_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 36 12 72 chunk004_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 24 12 84 chunk004_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 12 12 96 chunk004_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 4 0 12 108 chunk004_00 h01
  exact h00
theorem chunk005_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 0 12 = some ⟨-640002574044841589946121023619587436,34455456574336080964756280600304293⟩ := by decide +kernel
theorem chunk005_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 12 12 = some ⟨-3250237818491793857079283390031331688,-102851695656085385186471468124637546⟩ := by decide +kernel
theorem chunk005_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 24 12 = some ⟨-6158336587022365603368456321962382747,-346528622523999723934691134102534396⟩ := by decide +kernel
theorem chunk005_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 36 12 = some ⟨-7316568776158298052851007049481025261,-437217247619138298014241673751658150⟩ := by decide +kernel
theorem chunk005_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 48 12 = some ⟨-6246703337009232078443208237805273353,-376346429746189837143110267920913204⟩ := by decide +kernel
theorem chunk005_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 60 12 = some ⟨-4101781902883524068656700654554843256,-234618642583063065586972846823829178⟩ := by decide +kernel
theorem chunk005_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 72 12 = some ⟨-2129574028281142429362415044614621518,-113764433592748329752795120055090192⟩ := by decide +kernel
theorem chunk005_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 84 12 = some ⟨-890876244717720759720331334613845673,-43952719792935434165394075056872405⟩ := by decide +kernel
theorem chunk005_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 96 12 = some ⟨-304716645933179640292679681717399558,-13611102907404663840764911134545194⟩ := by decide +kernel
theorem chunk005_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 108 12 = some ⟨-85491922409057215840993750680689685,-3486381432587650734703694298053598⟩ := by decide +kernel

theorem row005 : row 5 = some (R 5) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk005_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 96 12 12 chunk005_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 84 12 24 chunk005_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 72 12 36 chunk005_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 60 12 48 chunk005_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 48 12 60 chunk005_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 36 12 72 chunk005_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 24 12 84 chunk005_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 12 12 96 chunk005_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 5 0 12 108 chunk005_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
