import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk044_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 0 12 = some ⟨5542878524091374540486502878617022503,17381257234985396316534414729773341249⟩ := by decide +kernel
theorem chunk044_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 12 12 = some ⟨34132554804131127711692294956917690585,71880391230500084502204036018762952270⟩ := by decide +kernel
theorem chunk044_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 24 12 = some ⟨62195929973655390768882047905890039441,106945000884961684633023073452120821275⟩ := by decide +kernel
theorem chunk044_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 36 12 = some ⟨70406283863677632825511567540963846739,108870865823884717096850296390478337951⟩ := by decide +kernel
theorem chunk044_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 48 12 = some ⟨59755406639033163111249500535069640978,86762489085115857842961123727557176024⟩ := by decide +kernel
theorem chunk044_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 60 12 = some ⟨40493183569317004260974574963055129878,56012281948997867219404389980576370345⟩ := by decide +kernel
theorem chunk044_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 72 12 = some ⟨22357625573044754442363269100543811241,29973282057150632217628157202098701847⟩ := by decide +kernel
theorem chunk044_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 84 12 = some ⟨9737418019854311471291528853687506683,14245332004338222935226288671594411953⟩ := by decide +kernel
theorem chunk044_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 96 12 = some ⟨3553963008426869078899362091893071761,5833875048928374896928502512048619147⟩ := by decide +kernel
theorem chunk044_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 108 12 = some ⟨1121922182509283157673895115442522272,2064026422011904439404447337995080136⟩ := by decide +kernel
theorem chunk044_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 120 12 = some ⟨309490738714954593973686395563460996,636350816679538229082252128780495456⟩ := by decide +kernel
theorem chunk044_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 132 12 = some ⟨75273882238910669855505291468028652,172179596083778993011842922784651081⟩ := by decide +kernel

theorem row044 : row 44 = some (R 44) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk044_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 120 12 12 chunk044_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 108 12 24 chunk044_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 96 12 36 chunk044_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 84 12 48 chunk044_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 72 12 60 chunk044_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 60 12 72 chunk044_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 48 12 84 chunk044_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 36 12 96 chunk044_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 24 12 108 chunk044_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 12 12 120 chunk044_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 44 0 12 132 chunk044_00 h01
  exact h00
theorem chunk045_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 0 12 = some ⟨5348046952097689817233769108255602944,16878388945450912646958863912026729031⟩ := by decide +kernel
theorem chunk045_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 12 12 = some ⟨32818524931697468819255182482376209357,69706396337540943789005010960569455015⟩ := by decide +kernel
theorem chunk045_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 24 12 = some ⟨59935711062002509511596111727141943917,104228845808538560049773044548886992301⟩ := by decide +kernel
theorem chunk045_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 36 12 = some ⟨68108099225349194486486702230213718302,106680928020576111453627534908877435407⟩ := by decide +kernel
theorem chunk045_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 48 12 = some ⟨58187410169852278995343457285677746687,85534800139058578106724661782945255275⟩ := by decide +kernel
theorem chunk045_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 60 12 = some ⟨39419503302527248839596907037328465883,55378678672052225854911831492993513573⟩ := by decide +kernel
theorem chunk045_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 72 12 = some ⟨21841468208573470026512406574061552692,29507407993275920616516668045155489163⟩ := by decide +kernel
theorem chunk045_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 84 12 = some ⟨9550531146856068078280992478299008019,13843237839904213844427833970544934089⟩ := by decide +kernel
theorem chunk045_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 96 12 = some ⟨3468153437889248214715844827962001245,5656062114940422576604695426600286427⟩ := by decide +kernel
theorem chunk045_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 108 12 = some ⟨1089670150245975515765919768316994062,1988924999827234726347656227962922991⟩ := by decide +kernel
theorem chunk045_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 120 12 = some ⟨298404345725161182119249026487159484,610092876158599208429557634268024661⟩ := by decide +kernel
theorem chunk045_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 132 12 = some ⟨72322452228183817838352613177355959,164603584069518331755766532017113726⟩ := by decide +kernel

theorem row045 : row 45 = some (R 45) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk045_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 120 12 12 chunk045_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 108 12 24 chunk045_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 96 12 36 chunk045_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 84 12 48 chunk045_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 72 12 60 chunk045_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 60 12 72 chunk045_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 48 12 84 chunk045_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 36 12 96 chunk045_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 24 12 108 chunk045_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 12 12 120 chunk045_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 45 0 12 132 chunk045_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
