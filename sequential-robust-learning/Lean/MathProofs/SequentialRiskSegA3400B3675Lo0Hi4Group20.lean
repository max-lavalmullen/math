import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk040_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 0 12 = some ⟨6163620209401427139015316119051899684,18634252451891960246568562136413081558⟩ := by decide +kernel
theorem chunk040_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 12 12 = some ⟨38360749722146902345100664464529961666,78409613953846199577279286025909505763⟩ := by decide +kernel
theorem chunk040_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 24 12 = some ⟨70141159609836704191801862631826943435,116120386334259662210458156117228596751⟩ := by decide +kernel
theorem chunk040_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 36 12 = some ⟨78559757078865218743134982224577944535,115858166556858594018454503310038727466⟩ := by decide +kernel
theorem chunk040_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 48 12 = some ⟨66154603643727429895184801980478627334,90671861666145898200027713611414284855⟩ := by decide +kernel
theorem chunk040_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 60 12 = some ⟨44535491519553381314220805034224847128,58156247801080491351354378546927734973⟩ := by decide +kernel
theorem chunk040_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 72 12 = some ⟨24023982510605737371834079808324499989,32248617198332746504561252377869916666⟩ := by decide +kernel
theorem chunk040_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 84 12 = some ⟨10456568951405730077672963597905149858,15714255630742025199665436392328039874⟩ := by decide +kernel
theorem chunk040_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 96 12 = some ⟨3910215196020414329331729392432135616,6542172785632031144956032556580280977⟩ := by decide +kernel
theorem chunk040_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 108 12 = some ⟨1261287194013972706134775615669166869,2356909322014828580405022817655073401⟩ := by decide +kernel
theorem chunk040_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 120 12 = some ⟨357602826140552415643205696825442554,740350997092752884916642043828387136⟩ := by decide +kernel
theorem chunk040_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 132 12 = some ⟨88849799442590863209565030717677709,204738556794878642245981266231763205⟩ := by decide +kernel

theorem row040 : row 40 = some (R 40) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk040_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 120 12 12 chunk040_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 108 12 24 chunk040_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 96 12 36 chunk040_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 84 12 48 chunk040_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 72 12 60 chunk040_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 60 12 72 chunk040_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 48 12 84 chunk040_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 36 12 96 chunk040_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 24 12 108 chunk040_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 12 12 120 chunk040_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 40 0 12 132 chunk040_00 h01
  exact h00
theorem chunk041_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 0 12 = some ⟨6026384690722039096131668691377452248,18399794591644308367489874821603277059⟩ := by decide +kernel
theorem chunk041_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 12 12 = some ⟨37461787625251637161568719426707708542,77063074784243459394286548667970090686⟩ := by decide +kernel
theorem chunk041_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 24 12 = some ⟨68307297568428089339156609836071120141,114326203864956911467144398936475137292⟩ := by decide +kernel
theorem chunk041_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 36 12 = some ⟨76605159054325727471505114270465429717,114312815832101857307811773647183446880⟩ := by decide +kernel
theorem chunk041_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 48 12 = some ⟨64455801944341657545245885235306865563,89887246040032848977283583787623118526⟩ := by decide +kernel
theorem chunk041_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 60 12 = some ⟨43498949822962947396163571437771483084,57723062550945638442545367891763560312⟩ := by decide +kernel
theorem chunk041_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 72 12 = some ⟨23620680411977995499965455943329500168,31659085168140095474991675494187273472⟩ := by decide +kernel
theorem chunk041_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 84 12 = some ⟨10257504059350304366905903842382997157,15401146461511795108783158238334467030⟩ := by decide +kernel
theorem chunk041_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 96 12 = some ⟨3804660436461239228280334811529154570,6375198518726006992603673452497088064⟩ := by decide +kernel
theorem chunk041_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 108 12 = some ⟨1222775871726387265133844659988549597,2292071862300904215566473622361612288⟩ := by decide +kernel
theorem chunk041_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 120 12 = some ⟨343493619000995638647031894592421429,714168817786389794293442771902428384⟩ := by decide +kernel
theorem chunk041_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 132 12 = some ⟨85059164274423368979369082414181720,196907687051369059789109134887559249⟩ := by decide +kernel

theorem row041 : row 41 = some (R 41) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk041_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 120 12 12 chunk041_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 108 12 24 chunk041_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 96 12 36 chunk041_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 84 12 48 chunk041_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 72 12 60 chunk041_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 60 12 72 chunk041_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 48 12 84 chunk041_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 36 12 96 chunk041_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 24 12 108 chunk041_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 12 12 120 chunk041_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 41 0 12 132 chunk041_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
