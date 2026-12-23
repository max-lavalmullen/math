import MathProofs.SequentialBernFallSegA3300B3400Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 0 12 = some ⟨1247467027497975936865539549439821561,13272988198819877945419277569516197398⟩ := by decide +kernel
theorem chunk018_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 12 12 = some ⟨7698815766662890760540540628376209311,33119670952951336031617078434774744234⟩ := by decide +kernel
theorem chunk018_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 24 12 = some ⟨9898357862154282456056394391272472755,25957823841810884292668065243305781543⟩ := by decide +kernel
theorem chunk018_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 36 12 = some ⟨5513373092492783730854515423049290494,12610769846659618442986920369508699060⟩ := by decide +kernel
theorem chunk018_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 48 12 = some ⟨1420727805224764209285854070498165031,3466570398220228621870755957144996474⟩ := by decide +kernel
theorem chunk018_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 60 12 = some ⟨189718823561869890057733815544042991,532196890276165686909497722735444613⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk018_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 48 12 12 chunk018_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 36 12 24 chunk018_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 24 12 36 chunk018_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 12 12 48 chunk018_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 18 0 12 60 chunk018_00 h01
  exact h00
theorem chunk019_00 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 0 12 = some ⟨-1049360182015443335465945368714513091,12138122697874715722055473292828601145⟩ := by decide +kernel
theorem chunk019_01 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 12 12 = some ⟨2734692252592241843334567950260814578,28094752005603164533353628279261645198⟩ := by decide +kernel
theorem chunk019_02 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 24 12 = some ⟨8370714392449792212987471883910444732,23260377390320809705878918414349659403⟩ := by decide +kernel
theorem chunk019_03 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 36 12 = some ⟨5395852732252428855085448720189402237,12220469981249142949175966780987302569⟩ := by decide +kernel
theorem chunk019_04 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 48 12 = some ⟨1432567535050519920906233537865434670,3459696008686145340877011023557116048⟩ := by decide +kernel
theorem chunk019_05 : bernJetChunk 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 60 12 = some ⟨191011503617718335245819949339053034,531569577778651611098178759072037972⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h05 := chunk019_05
  have h04 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 48 12 12 chunk019_04 h05
  have h03 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 36 12 24 chunk019_03 h04
  have h02 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 24 12 36 chunk019_02 h03
  have h01 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 12 12 48 chunk019_01 h02
  have h00 := bernJetChunk_append 1 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 48 72 19 0 12 60 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA3300B3400
