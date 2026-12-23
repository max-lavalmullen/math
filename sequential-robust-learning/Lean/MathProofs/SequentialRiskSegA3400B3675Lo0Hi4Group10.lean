import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk020_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 0 12 = some ⟨2929824551589929198000275195091364167,8812302408743510150894525919450604242⟩ := by decide +kernel
theorem chunk020_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 12 12 = some ⟨20709389097228727259574734610630825615,42879950359271167562504835849200748282⟩ := by decide +kernel
theorem chunk020_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 24 12 = some ⟨43092289362416267052751439689021785069,73582822482626685669550814728124446005⟩ := by decide +kernel
theorem chunk020_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 36 12 = some ⟨52784264667246349938985619712324844382,81618183370761468460444141369681265070⟩ := by decide +kernel
theorem chunk020_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 48 12 = some ⟨46093644743980545611566956970051668096,70158871223726025356037079963519427111⟩ := by decide +kernel
theorem chunk020_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 60 12 = some ⟨31921562459959935883567724717819195708,49160966456560645760919779116599969394⟩ := by decide +kernel
theorem chunk020_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 72 12 = some ⟨18340021016546524900769318095977870599,29171472044485509751098523494911350144⟩ := by decide +kernel
theorem chunk020_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 84 12 = some ⟨8973618539899900148815593616631782096,14926612343833415222381484192217932387⟩ := by decide +kernel
theorem chunk020_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 96 12 = some ⟨3780542639925998395592574855000486923,6665742670903050051090780686753878433⟩ := by decide +kernel
theorem chunk020_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 108 12 = some ⟨1389107548414625717738173294509827609,2613730042377146879117780156254608460⟩ := by decide +kernel
theorem chunk020_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 120 12 = some ⟨447666756723718806938679588296379173,901183194344768692995562384313965180⟩ := by decide +kernel
theorem chunk020_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 132 12 = some ⟨127099544937392285482867165147382829,274956868269492857597310625481169239⟩ := by decide +kernel

theorem row020 : row 20 = some (R 20) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk020_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 120 12 12 chunk020_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 108 12 24 chunk020_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 96 12 36 chunk020_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 84 12 48 chunk020_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 72 12 60 chunk020_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 60 12 72 chunk020_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 48 12 84 chunk020_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 36 12 96 chunk020_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 24 12 108 chunk020_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 12 12 120 chunk020_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 20 0 12 132 chunk020_00 h01
  exact h00
theorem chunk021_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 0 12 = some ⟨3267671033930482717524059585738800458,9567853250664861342681075893204258939⟩ := by decide +kernel
theorem chunk021_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 12 12 = some ⟨22756189072521657034096181949748001429,46630044894106047297316335897478907159⟩ := by decide +kernel
theorem chunk021_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 24 12 = some ⟨47057227121871463253783366110083901717,79204225162578344082755381671523851380⟩ := by decide +kernel
theorem chunk021_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 36 12 = some ⟨57436419094684206646491086476395144132,86279722556855569121474672586667659098⟩ := by decide +kernel
theorem chunk021_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 48 12 = some ⟨49507198957026420814813959111296621129,73573391147055082330702978770944823908⟩ := by decide +kernel
theorem chunk021_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 60 12 = some ⟨33957891311713341936599513117179255500,51277500154618701447755558074021710555⟩ := by decide +kernel
theorem chunk021_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 72 12 = some ⟨19350456716444469827266025598695172965,30265296561955417193795047072005742248⟩ := by decide +kernel
theorem chunk021_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 84 12 = some ⟨9365784297954145296317839119356501254,15428101556782784735930555732149198375⟩ := by decide +kernel
theorem chunk021_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 96 12 = some ⟨3913472134528877432744098982210874924,6864959673120561909162391747322928158⟩ := by decide +kernel
theorem chunk021_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 108 12 = some ⟨1429407328250812448923479005789869126,2676719767049889586000200129880993920⟩ := by decide +kernel
theorem chunk021_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 120 12 = some ⟨456973814527878097492702697627453411,920033874763730321333099788404157956⟩ := by decide +kernel
theorem chunk021_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 132 12 = some ⟨128634866164488849223229350526214215,279106367978786097925639904802890849⟩ := by decide +kernel

theorem row021 : row 21 = some (R 21) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk021_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 120 12 12 chunk021_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 108 12 24 chunk021_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 96 12 36 chunk021_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 84 12 48 chunk021_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 72 12 60 chunk021_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 60 12 72 chunk021_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 48 12 84 chunk021_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 36 12 96 chunk021_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 24 12 108 chunk021_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 12 12 120 chunk021_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 21 0 12 132 chunk021_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
