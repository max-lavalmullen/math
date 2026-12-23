import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 0 12 = some ⟨57596286286510738983433711088157582,306104668963337016412238756746428608⟩ := by decide +kernel
theorem chunk002_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 12 12 = some ⟨294421779318469275961843223344221207,1489186564065708275329741812327136751⟩ := by decide +kernel
theorem chunk002_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 24 12 = some ⟨383251557746297985004850042796103209,2153834738779749362586156048983144653⟩ := by decide +kernel
theorem chunk002_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 36 12 = some ⟨248079065237499964043747858127665252,1636515168660078586564983154538533809⟩ := by decide +kernel
theorem chunk002_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 48 12 = some ⟨94663159479133691716094348040342941,772095239668771986679549304635586361⟩ := by decide +kernel
theorem chunk002_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 60 12 = some ⟨22885324070790688784195590582830646,238234791744903924281363589807126379⟩ := by decide +kernel
theorem chunk002_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 72 12 = some ⟨3652115586461072070397427696217978,49687979531456764034886906425238539⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk002_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 60 12 12 chunk002_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 48 12 24 chunk002_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 36 12 36 chunk002_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 24 12 48 chunk002_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 12 12 60 chunk002_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 2 0 12 72 chunk002_00 h01
  exact h00
theorem chunk003_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 0 12 = some ⟨176188763398155163203388072000626372,706369599123746940215848385637127701⟩ := by decide +kernel
theorem chunk003_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 12 12 = some ⟨881272338331931911826968849617278103,3375908103875295125566452591476639548⟩ := by decide +kernel
theorem chunk003_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 24 12 = some ⟨1082580224236422116501110716699287866,4741726080740912489302090176454065757⟩ := by decide +kernel
theorem chunk003_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 36 12 = some ⟨649631812991665300969791156827772102,3442696558859491029576946274462506925⟩ := by decide +kernel
theorem chunk003_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 48 12 = some ⟨225655343050243467828667024732624219,1552042554061432123718424380905330432⟩ := by decide +kernel
theorem chunk003_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 60 12 = some ⟨48891965371920276097430535703668026,452227010062175390068182035204379952⟩ := by decide +kernel
theorem chunk003_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 72 12 = some ⟨6986069307569119470399718281292019,88500106197553960115073752695056954⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk003_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 60 12 12 chunk003_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 48 12 24 chunk003_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 36 12 36 chunk003_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 24 12 48 chunk003_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 12 12 60 chunk003_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 3 0 12 72 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
