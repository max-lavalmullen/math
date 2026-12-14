import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk048_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 0 12 = some ⟨4691971280768352207611156065162176953,15227835811392977289946935407911754436⟩ := by decide +kernel
theorem chunk048_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 12 12 = some ⟨28598853271492886390960349584879487084,62567237364869588061201548530435111083⟩ := by decide +kernel
theorem chunk048_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 24 12 = some ⟨52582172295187885614399940946664990662,94963933187780360539637607039926907553⟩ := by decide +kernel
theorem chunk048_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 36 12 = some ⟨60875633143310137471048161118807538983,99661077402593811644387460551113162107⟩ := by decide +kernel
theorem chunk048_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 48 12 = some ⟨52743160309806505666320034496622421253,81476520123667099836261892303515588246⟩ := by decide +kernel
theorem chunk048_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 60 12 = some ⟨36029424547785604286423520476755017552,53201533933814681711467783645267567380⟩ := by decide +kernel
theorem chunk048_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 72 12 = some ⟨19937927989878062386680664929538107449,28163611944961802635787950808228147555⟩ := by decide +kernel
theorem chunk048_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 84 12 = some ⟨8935588191729238641865969533998904576,12714587337359749946432286735904112132⟩ := by decide +kernel
theorem chunk048_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 96 12 = some ⟨3193707239397037099187162912776076370,5113394401428248344529645132540334386⟩ := by decide +kernel
theorem chunk048_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 108 12 = some ⟨985762388048230762139767521020454140,1776823640252994083087637074255370416⟩ := by decide +kernel
theorem chunk048_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 120 12 = some ⟨265351010796926848880808169253750755,537263823842797123883348977679124669⟩ := by decide +kernel
theorem chunk048_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 132 12 = some ⟨63162564916483460252590046704478858,142806091044211560654348104792861571⟩ := by decide +kernel

theorem row048 : row 48 = some (R 48) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk048_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 120 12 12 chunk048_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 108 12 24 chunk048_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 96 12 36 chunk048_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 84 12 48 chunk048_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 72 12 60 chunk048_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 60 12 72 chunk048_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 48 12 84 chunk048_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 36 12 96 chunk048_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 24 12 108 chunk048_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 12 12 120 chunk048_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 48 0 12 132 chunk048_00 h01
  exact h00
theorem chunk049_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 0 12 = some ⟨4433540905373056722001762511014538891,14604301061243886339305030782479678480⟩ := by decide +kernel
theorem chunk049_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 12 12 = some ⟨27053117701172459365538906949945093929,59962353724045673868632188749636611161⟩ := by decide +kernel
theorem chunk049_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 24 12 = some ⟨49956038037724886339331572418122204165,91553829997251941490032663105693396145⟩ := by decide +kernel
theorem chunk049_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 36 12 = some ⟨58218002681348528609731283626044725729,97050642279751743542149041376547811397⟩ := by decide +kernel
theorem chunk049_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 48 12 = some ⟨50652884052954304373955300619691318764,79886732693969615809637371962796161361⟩ := by decide +kernel
theorem chunk049_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 60 12 = some ⟨34662711763566682453009854023703951271,52321774460588077295865072523818438033⟩ := by decide +kernel
theorem chunk049_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 72 12 = some ⟨19169044784965407827362607871401704692,27708045146883618670160150329137334529⟩ := by decide +kernel
theorem chunk049_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 84 12 = some ⟨8628458753788810854571090127626228895,12333642137536715360662271382536812163⟩ := by decide +kernel
theorem chunk049_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 96 12 = some ⟨3083437635663802671450587407047074146,4925605756078304659451631857309569411⟩ := by decide +kernel
theorem chunk049_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 108 12 = some ⟨944830531501116042186676792993516151,1701480032885826851967547407913747581⟩ := by decide +kernel
theorem chunk049_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 120 12 = some ⟨253372276304660716910788243041956319,512141036943503695092324871531132788⟩ := by decide +kernel
theorem chunk049_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 132 12 = some ⟨59941304977379842359234004070217278,135488519673040761563052840429000682⟩ := by decide +kernel

theorem row049 : row 49 = some (R 49) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk049_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 120 12 12 chunk049_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 108 12 24 chunk049_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 96 12 36 chunk049_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 84 12 48 chunk049_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 72 12 60 chunk049_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 60 12 72 chunk049_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 48 12 84 chunk049_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 36 12 96 chunk049_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 24 12 108 chunk049_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 12 12 120 chunk049_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 49 0 12 132 chunk049_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
