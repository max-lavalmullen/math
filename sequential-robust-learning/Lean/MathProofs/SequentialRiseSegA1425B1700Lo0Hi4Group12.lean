import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk024_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 0 12 = some ⟨-32164892149387933427455448673387825417,-5431749134609504644032178291669875237⟩ := by decide +kernel
theorem chunk024_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 12 12 = some ⟨-133728541500841378196622340101381948323,-32965670837672912334316624684002094620⟩ := by decide +kernel
theorem chunk024_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 24 12 = some ⟨-175201319414638307403679732941205674376,-48277760967968291208524469470755892479⟩ := by decide +kernel
theorem chunk024_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 36 12 = some ⟨-140787777670902575673045480919100614400,-36115554169106679713761860088686549970⟩ := by decide +kernel
theorem chunk024_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 48 12 = some ⟨-75289180935131201963426936309188145164,-16858483964087721792897327846286804113⟩ := by decide +kernel
theorem chunk024_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 60 12 = some ⟨-28758560353657065305201301222008745465,-5787363142568619280050206465687904203⟩ := by decide +kernel
theorem chunk024_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 72 12 = some ⟨-8291142557935654456648172742964762762,-1523090713477886054612853205540258493⟩ := by decide +kernel
theorem chunk024_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 84 12 = some ⟨-1868942174939561028563549830170799247,-315027496665866908050700491028047797⟩ := by decide +kernel
theorem chunk024_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 96 12 = some ⟨-338967996558913821392841461246490857,-52175651059203858695800106316384313⟩ := by decide +kernel
theorem chunk024_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 108 12 = some ⟨-50360004797185330058703595885090911,-7094144357596841168835154872521192⟩ := by decide +kernel

theorem row024 : row 24 = some (R 24) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk024_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 96 12 12 chunk024_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 84 12 24 chunk024_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 72 12 36 chunk024_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 60 12 48 chunk024_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 48 12 60 chunk024_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 36 12 72 chunk024_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 24 12 84 chunk024_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 12 12 96 chunk024_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 24 0 12 108 chunk024_00 h01
  exact h00
theorem chunk025_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 0 12 = some ⟨-34945488432985515589033058112721651157,-5458439663798363579932447263950850873⟩ := by decide +kernel
theorem chunk025_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 12 12 = some ⟨-143396042912558550507960657957208590239,-33230624127131986711631191194520509864⟩ := by decide +kernel
theorem chunk025_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 24 12 = some ⟨-184030372472700192544794143832782806537,-48509254852978591973274041788642870426⟩ := by decide +kernel
theorem chunk025_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 36 12 = some ⟨-144891505329777372942043197012711614003,-36719697091142986744371366174212468666⟩ := by decide +kernel
theorem chunk025_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 48 12 = some ⟨-76339132993149881780342872022724833952,-17156766014711568040987529138285921455⟩ := by decide +kernel
theorem chunk025_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 60 12 = some ⟨-28625012649387322366627698360105278925,-5845894656606376841629000072506972081⟩ := by decide +kernel
theorem chunk025_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 72 12 = some ⟨-8068207566406735502634980844186633459,-1515677588599757292694214738518963634⟩ := by decide +kernel
theorem chunk025_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 84 12 = some ⟨-1776516826753015218670167121789065686,-306066187099446789399691054433507276⟩ := by decide +kernel
theorem chunk025_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 96 12 = some ⟨-314138698382625411878069504403198961,-49503223127293160667111130080562751⟩ := by decide +kernel
theorem chunk025_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 108 12 = some ⟨-45483769001711789120630564951457136,-6545591558499521499287499729306678⟩ := by decide +kernel

theorem row025 : row 25 = some (R 25) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk025_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 96 12 12 chunk025_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 84 12 24 chunk025_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 72 12 36 chunk025_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 60 12 48 chunk025_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 48 12 60 chunk025_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 36 12 72 chunk025_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 24 12 84 chunk025_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 12 12 96 chunk025_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 25 0 12 108 chunk025_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
