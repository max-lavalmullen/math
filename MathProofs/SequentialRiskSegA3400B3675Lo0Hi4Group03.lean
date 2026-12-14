import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk006_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 0 12 = some ⟨103495944832188573433971316884613118,525689601985140988439039574486364312⟩ := by decide +kernel
theorem chunk006_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 12 12 = some ⟨771828372211215907358730455917335101,2824078792254528113393443504932219137⟩ := by decide +kernel
theorem chunk006_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 24 12 = some ⟨1719994633915772941490081253199287042,5856904543216227273751223023698114457⟩ := by decide +kernel
theorem chunk006_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 36 12 = some ⟨2369823788494407372466598493871383748,7889274610341330610941728794425937097⟩ := by decide +kernel
theorem chunk006_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 48 12 = some ⟨2444748288038020894522245991768912221,8048694277735365682223539943407322709⟩ := by decide +kernel
theorem chunk006_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 60 12 = some ⟨2038744770826476857771764221156558263,6602653073402455100787103495223164279⟩ := by decide +kernel
theorem chunk006_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 72 12 = some ⟨1421270751246196386894694987283301105,4517271112159237317924174261052639602⟩ := by decide +kernel
theorem chunk006_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 84 12 = some ⟨829827824998901860146104404676522436,2627121018575127530560195579594292065⟩ := by decide +kernel
theorem chunk006_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 96 12 = some ⟨416907890231868250126362767787411663,1315350790783040017926589378693798493⟩ := by decide +kernel
theorem chunk006_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 108 12 = some ⟨181760008590707039783939582702851241,572374180827545104092020092749205780⟩ := by decide +kernel
theorem chunk006_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 120 12 = some ⟨68998250775486748683997778968275824,217523956726432755445219889713551066⟩ := by decide +kernel
theorem chunk006_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 132 12 = some ⟨23086070473179385065370841217968734,72720863096005515331644481837320954⟩ := by decide +kernel

theorem row006 : row 6 = some (R 6) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk006_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 120 12 12 chunk006_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 108 12 24 chunk006_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 96 12 36 chunk006_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 84 12 48 chunk006_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 72 12 60 chunk006_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 60 12 72 chunk006_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 48 12 84 chunk006_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 36 12 96 chunk006_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 24 12 108 chunk006_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 12 12 120 chunk006_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 6 0 12 132 chunk006_00 h01
  exact h00
theorem chunk007_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 0 12 = some ⟨157837192036913142335104315222704089,765779957541527654481068998073201493⟩ := by decide +kernel
theorem chunk007_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 12 12 = some ⟨1229885346268388677491265337275404818,4051919201041027390698874074868915178⟩ := by decide +kernel
theorem chunk007_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 24 12 = some ⟨2745327019950375385825997298653767844,8373185379708423403502294195547326983⟩ := by decide +kernel
theorem chunk007_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 36 12 = some ⟨3788074475637246257451570250092322803,11141622955590641085328182007568970063⟩ := by decide +kernel
theorem chunk007_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 48 12 = some ⟨3873129650102945924575309758362170598,11220601852909728198470521246999290191⟩ := by decide +kernel
theorem chunk007_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 60 12 = some ⟨3188980664597415094806587545249122394,9102062196651722160654207028005759358⟩ := by decide +kernel
theorem chunk007_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 72 12 = some ⟨2172371450436670914610657596048674546,6124733438374245234427190005355152711⟩ := by decide +kernel
theorem chunk007_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 84 12 = some ⟨1255212844417565576442430208603751122,3512057243398938930717753002049230963⟩ := by decide +kernel
theorem chunk007_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 96 12 = some ⟨623294937234755603494340805042142734,1736041756843698788233805840053736197⟩ := by decide +kernel
theorem chunk007_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 108 12 = some ⟨268043126228390745049090866864981094,744839567308336770665577633188429604⟩ := by decide +kernel
theorem chunk007_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 120 12 = some ⟨100482468220673243045561233940566546,279523598681764657045864711968050209⟩ := by decide +kernel
theorem chunk007_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 132 12 = some ⟨32959437221186321229278876579449449,92468298830683193224883564512431800⟩ := by decide +kernel

theorem row007 : row 7 = some (R 7) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk007_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 120 12 12 chunk007_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 108 12 24 chunk007_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 96 12 36 chunk007_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 84 12 48 chunk007_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 72 12 60 chunk007_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 60 12 72 chunk007_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 48 12 84 chunk007_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 36 12 96 chunk007_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 24 12 108 chunk007_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 12 12 120 chunk007_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 7 0 12 132 chunk007_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
