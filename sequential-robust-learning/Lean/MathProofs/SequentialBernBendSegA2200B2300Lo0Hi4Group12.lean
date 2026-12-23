import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 0 12 = some ⟨-119640113855909617979760193826978797000,-9735718899705791651088164556228627385⟩ := by decide +kernel
theorem chunk024_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 12 12 = some ⟨-286769267127555068277461071732836975872,-63234456346017988614805333894740727040⟩ := by decide +kernel
theorem chunk024_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 24 12 = some ⟨-157760414879733846731506289007604511298,-58912834724790027502229709830839297500⟩ := by decide +kernel
theorem chunk024_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 36 12 = some ⟨-38838283584928133610695222639864325528,-15553255918555368065213706197482198432⟩ := by decide +kernel
theorem chunk024_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 48 12 = some ⟨-3712576968366090139068466431736951243,-572058470745864904434249751962996864⟩ := by decide +kernel
theorem chunk024_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 60 12 = some ⟨63813480757223363419044870144045516,555521750129870498737615011327262400⟩ := by decide +kernel
theorem chunk024_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 72 12 = some ⟨20257033707877693821443667625055573,112714843482321233976409790085851210⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk024_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 60 12 12 chunk024_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 48 12 24 chunk024_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 36 12 36 chunk024_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 24 12 48 chunk024_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 12 12 60 chunk024_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 24 0 12 72 chunk024_00 h01
  exact h00
theorem chunk025_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 0 12 = some ⟨-120747527406214056923397301754233422327,-2596152124008928388146497329032406314⟩ := by decide +kernel
theorem chunk025_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 12 12 = some ⟨-285017989980936863852932145557263127614,-55223354117558066385398097411545606992⟩ := by decide +kernel
theorem chunk025_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 24 12 = some ⟨-163220723049029683730595248122859077023,-59568798725530348813689131994389355478⟩ := by decide +kernel
theorem chunk025_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 36 12 = some ⟨-41560422458827186763408081426063735753,-17440124267963479031212211454759222381⟩ := by decide +kernel
theorem chunk025_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 48 12 = some ⟨-4344261265087958211057321743494998027,-911033921529048076433017941432014284⟩ := by decide +kernel
theorem chunk025_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 60 12 = some ⟨34069895758626478330768743617010623,467590345659881253697601222847481259⟩ := by decide +kernel
theorem chunk025_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 72 12 = some ⟨17810540382124343109134692100091377,101718715330053021239539484688071252⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk025_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 60 12 12 chunk025_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 48 12 24 chunk025_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 36 12 36 chunk025_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 24 12 48 chunk025_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 12 12 60 chunk025_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 25 0 12 72 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
