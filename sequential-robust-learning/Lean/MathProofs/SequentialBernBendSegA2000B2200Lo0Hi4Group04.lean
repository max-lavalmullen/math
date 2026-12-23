import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk008_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 0 12 = some ⟨572205252558513515160486087140225288,5882403079716644953253187223018285895⟩ := by decide +kernel
theorem chunk008_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 12 12 = some ⟨2504561238257464826230390677242878153,22306499604695698483071558947842437281⟩ := by decide +kernel
theorem chunk008_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 24 12 = some ⟨447722734561229961193155701547861872,23109167966722540478936346698236608579⟩ := by decide +kernel
theorem chunk008_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 36 12 = some ⟨-574793738299016768704815896573551801,11648249047016157806948776010544512856⟩ := by decide +kernel
theorem chunk008_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 48 12 = some ⟨-9902961653772763393295025955960086,3978636875769644782391523147345275353⟩ := by decide +kernel
theorem chunk008_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 60 12 = some ⟨26771034149721216878543683160443919,944789548725857457862465519671110909⟩ := by decide +kernel
theorem chunk008_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 72 12 = some ⟨8870022180208876667644523595184789,159790280872721681314305308175509010⟩ := by decide +kernel

theorem row008 : row 8 = some (R 8) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk008_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 60 12 12 chunk008_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 48 12 24 chunk008_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 36 12 36 chunk008_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 24 12 48 chunk008_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 12 12 60 chunk008_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 8 0 12 72 chunk008_00 h01
  exact h00
theorem chunk009_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 0 12 = some ⟨-194220003523806808977432399035592262,7278005788277890135835820611776206313⟩ := by decide +kernel
theorem chunk009_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 12 12 = some ⟨-886459991324854374108534036237693806,25527832811433900771884280913862395682⟩ := by decide +kernel
theorem chunk009_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 24 12 = some ⟨-5356475362313150112420980552095214911,24258610524832939729098894181820708435⟩ := by decide +kernel
theorem chunk009_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 36 12 = some ⟨-3280290566017610901684413693623010583,11316042007785741411594604376331413620⟩ := by decide +kernel
theorem chunk009_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 48 12 = some ⟨-422102186842123516703491221278855902,3854603741989778583212432387815545321⟩ := by decide +kernel
theorem chunk009_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 60 12 = some ⟨18040760410369102469846760829708897,947250212392874708279333192533486093⟩ := by decide +kernel
theorem chunk009_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 72 12 = some ⟨11104642098670467643360830210240685,165283086159465532665433521493753139⟩ := by decide +kernel

theorem row009 : row 9 = some (R 9) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk009_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 60 12 12 chunk009_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 48 12 24 chunk009_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 36 12 36 chunk009_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 24 12 48 chunk009_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 12 12 60 chunk009_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 9 0 12 72 chunk009_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
