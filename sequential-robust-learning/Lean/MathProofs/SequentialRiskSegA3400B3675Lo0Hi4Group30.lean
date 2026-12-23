import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk060_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 0 12 = some ⟨1932230443987803401927516666900689671,7419955263795149072134378541443518362⟩ := by decide +kernel
theorem chunk060_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 12 12 = some ⟨11939313753969171145707487683004909169,31081511321569091342702309863273103406⟩ := by decide +kernel
theorem chunk060_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 24 12 = some ⟨24095926908780412272808671547854563625,53156665051414013190842948574331367499⟩ := by decide +kernel
theorem chunk060_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 36 12 = some ⟨31666335115156276914936464884756744657,64760341978487291802582378542433147189⟩ := by decide +kernel
theorem chunk060_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 48 12 = some ⟨30335810500729732260908897601532094680,59012542414768305755437927986690464752⟩ := by decide +kernel
theorem chunk060_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 60 12 = some ⟨21701206693846143880430879657551901416,40450144964779237505983985790562557376⟩ := by decide +kernel
theorem chunk060_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 72 12 = some ⟨11962166284373688986254329705815288770,21343869823260409913228779340431310838⟩ := by decide +kernel
theorem chunk060_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 84 12 = some ⟨5308801408045457023223974512937471752,8976265086187289117818982875629395014⟩ := by decide +kernel
theorem chunk060_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 96 12 = some ⟨1971626580156197311831776488773325608,3128299718374668740493248895352058448⟩ := by decide +kernel
theorem chunk060_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 108 12 = some ⟨598906287559248518933423828496247224,975589754786791017665808092191699021⟩ := by decide +kernel
theorem chunk060_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 120 12 = some ⟨150830431531080589025007701984903320,279671292862118222997337394641473238⟩ := by decide +kernel
theorem chunk060_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 132 12 = some ⟨33538071144043889222843232058376849,70642801110467607717755732478618067⟩ := by decide +kernel

theorem row060 : row 60 = some (R 60) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk060_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 120 12 12 chunk060_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 108 12 24 chunk060_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 96 12 36 chunk060_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 84 12 48 chunk060_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 72 12 60 chunk060_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 60 12 72 chunk060_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 48 12 84 chunk060_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 36 12 96 chunk060_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 24 12 108 chunk060_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 12 12 120 chunk060_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 60 0 12 132 chunk060_00 h01
  exact h00
theorem chunk061_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 0 12 = some ⟨1747424424445852846894565252454554259,6856964732696776530217487139558344051⟩ := by decide +kernel
theorem chunk061_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 12 12 = some ⟨10861766242802364233376038549886389550,28783326039729250732809316943440827743⟩ := by decide +kernel
theorem chunk061_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 24 12 = some ⟨22201896328528779409278689381861788809,49916130352738864760105281433018968631⟩ := by decide +kernel
theorem chunk061_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 36 12 = some ⟨29642245220934843514639177461321755120,61744615569694740039490447217597439937⟩ := by decide +kernel
theorem chunk061_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 48 12 = some ⟨28693757104018367462173084680221048235,57029327265970386939849336243946819022⟩ := by decide +kernel
theorem chunk061_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 60 12 = some ⟨20619950500159282727179830882739674667,39316062217937837673480951179436318286⟩ := by decide +kernel
theorem chunk061_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 72 12 = some ⟨11395468656950389475899558577342167045,20711490796980874593665349792003568427⟩ := by decide +kernel
theorem chunk061_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 84 12 = some ⟨5048007984317709354654813064240968543,8696427109307688757844977315861484000⟩ := by decide +kernel
theorem chunk061_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 96 12 = some ⟨1867013189113961573877253869908425745,3011346217292573624516360321208202362⟩ := by decide +kernel
theorem chunk061_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 108 12 = some ⟨572838280733338451881444345819585250,925534130627026878341115489799347749⟩ := by decide +kernel
theorem chunk061_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 120 12 = some ⟨143571695703009060539974517128983335,263181343485254865694351420029460443⟩ := by decide +kernel
theorem chunk061_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 132 12 = some ⟨31779364502313491268526061615233526,66273343684337259217353317503106744⟩ := by decide +kernel

theorem row061 : row 61 = some (R 61) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk061_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 120 12 12 chunk061_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 108 12 24 chunk061_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 96 12 36 chunk061_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 84 12 48 chunk061_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 72 12 60 chunk061_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 60 12 72 chunk061_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 48 12 84 chunk061_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 36 12 96 chunk061_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 24 12 108 chunk061_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 12 12 120 chunk061_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 61 0 12 132 chunk061_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
