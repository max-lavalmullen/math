import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk058_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 0 12 = some ⟨2324801047678943770783037190891686936,8648993908571720983748694052407353483⟩ := by decide +kernel
theorem chunk058_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 12 12 = some ⟨14292751138547834264762102426691421725,35961213464965670289177877042171206934⟩ := by decide +kernel
theorem chunk058_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 24 12 = some ⟨28243007422435731729095962783864030465,59817092452412409263740200271469135615⟩ := by decide +kernel
theorem chunk058_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 36 12 = some ⟨36166827945875447498588928527742077452,70772800040075919723645519177621892539⟩ := by decide +kernel
theorem chunk058_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 48 12 = some ⟨33870396243828269773841997403552256764,63144017817693680250447791813878796892⟩ := by decide +kernel
theorem chunk058_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 60 12 = some ⟨23973945544696014327317826971439982723,42832880517986781254385572668360316208⟩ := by decide +kernel
theorem chunk058_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 72 12 = some ⟨13250578172894285751233410514518931088,22563959782334351804767538340775724424⟩ := by decide +kernel
theorem chunk058_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 84 12 = some ⟨5909040529958169117955234564164929985,9544957076034007612901594631400701539⟩ := by decide +kernel
theorem chunk058_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 96 12 = some ⟨2200933430683571600430595287737895951,3378536691999180021327480305250900549⟩ := by decide +kernel
theorem chunk058_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 108 12 = some ⟨658857004843811150254361801975047021,1090454159719894213488881801079427067⟩ := by decide +kernel
theorem chunk058_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 120 12 = some ⟨167624916816939374119318122513369059,315407290522077065355588554056401872⟩ := by decide +kernel
theorem chunk058_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 132 12 = some ⟨37711998363835215400998090862870552,80394876290027764639892568385454449⟩ := by decide +kernel

theorem row058 : row 58 = some (R 58) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk058_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 120 12 12 chunk058_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 108 12 24 chunk058_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 96 12 36 chunk058_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 84 12 48 chunk058_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 72 12 60 chunk058_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 60 12 72 chunk058_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 48 12 84 chunk058_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 36 12 96 chunk058_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 24 12 108 chunk058_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 12 12 120 chunk058_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 58 0 12 132 chunk058_00 h01
  exact h00
theorem chunk059_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 0 12 = some ⟨2124889597636460222083525542619888082,8019193740735234476852300466315212487⟩ := by decide +kernel
theorem chunk059_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 12 12 = some ⟨13083489178937032281068219836673414385,33471316617547373915863924758850238235⟩ := by decide +kernel
theorem chunk059_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 24 12 = some ⟨26116817931523635053940703059658403545,56368146617257974073004398115133123201⟩ := by decide +kernel
theorem chunk059_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 36 12 = some ⟨33883430649208974947938883785144058502,67577632529045049573395301449433373094⟩ := by decide +kernel
theorem chunk059_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 48 12 = some ⟨32092781526490024626570899599668499751,60978882550281730361014088272828064021⟩ := by decide +kernel
theorem chunk059_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 60 12 = some ⟨22825047801865521045571045929624198524,41561909544307458117494875634022574933⟩ := by decide +kernel
theorem chunk059_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 72 12 = some ⟨12597038648091462643648302329120055096,21888711294519480464398362455879162821⟩ := by decide +kernel
theorem chunk059_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 84 12 = some ⟨5609047128232339187581414482533378110,9229881324167144691688686229997972260⟩ := by decide +kernel
theorem chunk059_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 96 12 = some ⟨2087365997334351158305724943513048416,3240865911375858098978303508470672138⟩ := by decide +kernel
theorem chunk059_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 108 12 = some ⟨628460009336681101446344478069564590,1028902311126651189416685846440225499⟩ := by decide +kernel
theorem chunk059_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 120 12 = some ⟨159007060776591947284287152192228141,296332859211308443416990245894998676⟩ := by decide +kernel
theorem chunk059_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 132 12 = some ⟨35633543395091476545995218501774673,75175483413305884320582644530227441⟩ := by decide +kernel

theorem row059 : row 59 = some (R 59) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk059_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 120 12 12 chunk059_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 108 12 24 chunk059_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 96 12 36 chunk059_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 84 12 48 chunk059_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 72 12 60 chunk059_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 60 12 72 chunk059_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 48 12 84 chunk059_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 36 12 96 chunk059_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 24 12 108 chunk059_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 12 12 120 chunk059_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 59 0 12 132 chunk059_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
