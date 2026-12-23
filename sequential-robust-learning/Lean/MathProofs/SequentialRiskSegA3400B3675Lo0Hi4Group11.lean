import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk022_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 0 12 = some ⟨3544933315328765672033079109767202349,10601081309404095153491973300150663959⟩ := by decide +kernel
theorem chunk022_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 12 12 = some ⟨24801006087441059272916430183344848206,50539820180618699871667178147696649834⟩ := by decide +kernel
theorem chunk022_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 24 12 = some ⟨50953053795400956308374814653134616263,84696280831594391106430430429392639822⟩ := by decide +kernel
theorem chunk022_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 36 12 = some ⟨61640765688931293349800524044559075383,90672666296205613820505337910961011351⟩ := by decide +kernel
theorem chunk022_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 48 12 = some ⟨52699644855459817967016016572166985612,76547709728506501199730300958603850311⟩ := by decide +kernel
theorem chunk022_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 60 12 = some ⟨35870244512516443295338215480330903160,53054083896880313821930938875224379156⟩ := by decide +kernel
theorem chunk022_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 72 12 = some ⟨20235084647874449232456145245012628869,31227790152801206818907991233989407348⟩ := by decide +kernel
theorem chunk022_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 84 12 = some ⟨9698813123405612639257356338449977020,15862525523647032068807913730205463079⟩ := by decide +kernel
theorem chunk022_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 96 12 = some ⟨4030382301294891806871132699981184376,7022740249205061153059156283176651554⟩ := by decide +kernel
theorem chunk022_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 108 12 = some ⟨1461598089623988906227636127077906158,2730006287215043961167755146332581239⟩ := by decide +kernel
theorem chunk022_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 120 12 = some ⟨462544684428616901876151419739831659,933714220498634823353658617613174711⟩ := by decide +kernel
theorem chunk022_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 132 12 = some ⟨129466362607722805068944608833082744,281977623079104656570363458190638374⟩ := by decide +kernel

theorem row022 : row 22 = some (R 22) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk022_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 120 12 12 chunk022_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 108 12 24 chunk022_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 96 12 36 chunk022_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 84 12 48 chunk022_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 72 12 60 chunk022_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 60 12 72 chunk022_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 48 12 84 chunk022_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 36 12 96 chunk022_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 24 12 108 chunk022_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 12 12 120 chunk022_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 22 0 12 132 chunk022_00 h01
  exact h00
theorem chunk023_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 0 12 = some ⟨3888125587069370678052240450098761002,11401314925371369573767106711809155391⟩ := by decide +kernel
theorem chunk023_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 12 12 = some ⟨26829639049126224224087357774221180930,54291224763049005207256330812784755255⟩ := by decide +kernel
theorem chunk023_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 24 12 = some ⟨54391655250918817090842113465580421121,90019216065754585341507687605606463533⟩ := by decide +kernel
theorem chunk023_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 36 12 = some ⟨65753110168340460738207922400483266133,94970144304987011335367085585938151343⟩ := by decide +kernel
theorem chunk023_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 48 12 = some ⟨55786884688110568828669723963669289622,79264207831151612773139480963987072148⟩ := by decide +kernel
theorem chunk023_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 60 12 = some ⟨37486773868141534775461871891555162093,54774180511782544343312834710826775760⟩ := by decide +kernel
theorem chunk023_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 72 12 = some ⟨20971473055026418686010091866744320505,32176610867472400093041261369184363070⟩ := by decide +kernel
theorem chunk023_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 84 12 = some ⟨10000512463464295201672834192726577166,16267539762201948429039399484508389001⟩ := by decide +kernel
theorem chunk023_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 96 12 = some ⟨4116496641374426512379602745562004976,7174783374348422296302990728103173742⟩ := by decide +kernel
theorem chunk023_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 108 12 = some ⟨1479946199725650522503460494351897065,2780788384608481635579074348166077427⟩ := by decide +kernel
theorem chunk023_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 120 12 = some ⟨466493252894772229826352691257968381,949280483279923807049496230854811074⟩ := by decide +kernel
theorem chunk023_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 132 12 = some ⟨129489841075654840517336021392717093,284178260550263501801097438328967649⟩ := by decide +kernel

theorem row023 : row 23 = some (R 23) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk023_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 120 12 12 chunk023_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 108 12 24 chunk023_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 96 12 36 chunk023_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 84 12 48 chunk023_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 72 12 60 chunk023_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 60 12 72 chunk023_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 48 12 84 chunk023_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 36 12 96 chunk023_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 24 12 108 chunk023_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 12 12 120 chunk023_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 23 0 12 132 chunk023_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
