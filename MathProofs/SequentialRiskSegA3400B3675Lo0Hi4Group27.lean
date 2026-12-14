import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk054_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 0 12 = some ⟨3216943787682022447309499377400859459,11260398862147371022105492565881183416⟩ := by decide +kernel
theorem chunk054_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 12 12 = some ⟨19615068059614375375782508417394562395,46444355308694762220253632653753101768⟩ := by decide +kernel
theorem chunk054_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 24 12 = some ⟨37357887196500274633518627279866675157,73907560138460242848248989420003658764⟩ := by decide +kernel
theorem chunk054_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 36 12 = some ⟨45565782365270716859657426700805138860,82736476258560009725707266291739125021⟩ := by decide +kernel
theorem chunk054_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 48 12 = some ⟨41187617195295547031302367173058257334,71011813957909375888354015287668140955⟩ := by decide +kernel
theorem chunk054_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 60 12 = some ⟨28559275644015386274495850266735976801,47328230356750107157448990480348835282⟩ := by decide +kernel
theorem chunk054_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 72 12 = some ⟨15728438286849277902172953248088689088,24962658126823945656687933149536928614⟩ := by decide +kernel
theorem chunk054_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 84 12 = some ⟨7105685005347972991196159460235172496,10701465845252906826411945524415731864⟩ := by decide +kernel
theorem chunk054_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 96 12 = some ⟨2609528228602436402442145746016492897,3989640410785712760984248042186241666⟩ := by decide +kernel
theorem chunk054_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 108 12 = some ⟨778088100528311849408953396834269330,1345168129405997347161288348369293141⟩ := by decide +kernel
theorem chunk054_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 120 12 = some ⟨202325112535151665398695434795060548,395844392057722496914230756297150501⟩ := by decide +kernel
theorem chunk054_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 132 12 = some ⟨46383634833651223705096305744313152,102532031501325555908822449857789948⟩ := by decide +kernel

theorem row054 : row 54 = some (R 54) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk054_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 120 12 12 chunk054_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 108 12 24 chunk054_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 96 12 36 chunk054_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 84 12 48 chunk054_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 72 12 60 chunk054_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 60 12 72 chunk054_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 48 12 84 chunk054_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 36 12 96 chunk054_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 24 12 108 chunk054_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 12 12 120 chunk054_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 54 0 12 132 chunk054_00 h01
  exact h00
theorem chunk055_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 0 12 = some ⟨2988924506530597248798552085664084299,10573002817548950365744237252826491900⟩ := by decide +kernel
theorem chunk055_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 12 12 = some ⟨18248139766945694387891175741483422022,43702695509331148370140520806108722656⟩ := by decide +kernel
theorem chunk055_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 24 12 = some ⟨35038040454137919754447819754143471549,70303442515254049714658861269828859087⟩ := by decide +kernel
theorem chunk055_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 36 12 = some ⟨43190711537156972842025957402568663058,79680825873027664644892467507594484494⟩ := by decide +kernel
theorem chunk055_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 48 12 = some ⟨39379768164764092073169775668937966861,68975320352445549058974786285768792678⟩ := by decide +kernel
theorem chunk055_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 60 12 = some ⟨27523682710838485776995342014301785241,46174927838566163783437888135486875819⟩ := by decide +kernel
theorem chunk055_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 72 12 = some ⟨15166489846882903419405218214985879734,24364019430397998591075656733781162280⟩ := by decide +kernel
theorem chunk055_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 84 12 = some ⟨6831158635253425349954888968017775606,10416385981508273419635241108981872936⟩ := by decide +kernel
theorem chunk055_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 96 12 = some ⟨2524728969125473190839153549774783742,3801331169924248873876124244183690250⟩ := by decide +kernel
theorem chunk055_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 108 12 = some ⟨749415401506543447617322804602395356,1272451777309576039131356608722528329⟩ := by decide +kernel
theorem chunk055_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 120 12 = some ⟨194138667259312161401847850808212542,372980170662402375216030672256025887⟩ := by decide +kernel
theorem chunk055_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 132 12 = some ⟨44326426258027200200061340581461580,96323970799885438555503522989326898⟩ := by decide +kernel

theorem row055 : row 55 = some (R 55) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk055_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 120 12 12 chunk055_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 108 12 24 chunk055_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 96 12 36 chunk055_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 84 12 48 chunk055_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 72 12 60 chunk055_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 60 12 72 chunk055_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 48 12 84 chunk055_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 36 12 96 chunk055_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 24 12 108 chunk055_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 12 12 120 chunk055_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 55 0 12 132 chunk055_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
