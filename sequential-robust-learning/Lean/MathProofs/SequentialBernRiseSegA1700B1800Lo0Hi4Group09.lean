import MathProofs.SequentialBernRiseSegA1700B1800Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 0 12 = some ⟨-38562538274592777151809729095460335014,-14021586130368113082606865408196618074⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 12 12 = some ⟨-124581590194725377910413584964511928407,-50240718139877491196359596187103157350⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 24 12 = some ⟨-100717198435185747403545019595249016768,-36337711931487041729922023413874586373⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 36 12 = some ⟨-38470635525322123842132059252281804551,-12194138592192886213028511911126419313⟩ := by decide +kernel
theorem chunk018_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 48 12 = some ⟨-8309630358977889123446911818017632552,-2355716223470595422369037393242864250⟩ := by decide +kernel
theorem chunk018_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 60 12 = some ⟨-1112884209123138088658659292075155649,-278763935815126176912494701290982385⟩ := by decide +kernel
theorem chunk018_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 72 12 = some ⟨-97813749114393427928136697369295845,-21446216079725085413257509035591378⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk018_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 60 12 12 chunk018_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 48 12 24 chunk018_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 36 12 36 chunk018_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 24 12 48 chunk018_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 12 12 60 chunk018_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 18 0 12 72 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 0 12 = some ⟨-40204512235119395870005218425588007231,-14905475867319649357832506444785001948⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 12 12 = some ⟨-128635403534997135705374710567355470800,-51070791810365339840506943465899674309⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 24 12 = some ⟨-101422767508408969660855486042656718040,-36547645139761183884845397039023952145⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 36 12 = some ⟨-38155815904013168855075365804902647517,-12289911346577862574401474509312671511⟩ := by decide +kernel
theorem chunk019_04 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 48 12 = some ⟨-8068004101812542444474048098134695510,-2323037925929115596892631984568474642⟩ := by decide +kernel
theorem chunk019_05 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 60 12 = some ⟨-1045839489144661600054330933546637523,-265674234189733369752790133450603841⟩ := by decide +kernel
theorem chunk019_06 : bernJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 72 12 = some ⟨-88385967423321799939639488564151573,-19590463932122112778369838947231888⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk019_06
  have h05 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 60 12 12 chunk019_05 h06
  have h04 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 48 12 24 chunk019_04 h05
  have h03 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 36 12 36 chunk019_03 h04
  have h02 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 24 12 48 chunk019_02 h03
  have h01 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 12 12 60 chunk019_01 h02
  have h00 := bernJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 19 0 12 72 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA1700B1800
