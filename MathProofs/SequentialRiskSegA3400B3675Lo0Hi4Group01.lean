import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 0 12 = some ⟨1705934638254497297197326620134483,53657820791155717916857073938145733⟩ := by decide +kernel
theorem chunk002_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 12 12 = some ⟨16611530176569374502073659855366746,281480875137746154798341222965527145⟩ := by decide +kernel
theorem chunk002_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 24 12 = some ⟨41092205707677791861060280122265420,588307226786178130240024405943851349⟩ := by decide +kernel
theorem chunk002_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 36 12 = some ⟨59894814048452020519719651401071812,809692200078838946149474675234937774⟩ := by decide +kernel
theorem chunk002_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 48 12 = some ⟨63876162168036150026837055712141423,853503437698565634700892374679543758⟩ := by decide +kernel
theorem chunk002_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 60 12 = some ⟨55827861205789642384884696252344694,731217213452148834890021779587749728⟩ := by decide +kernel
theorem chunk002_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 72 12 = some ⟨40494788683928505043407155129027063,527007165582867085936453419869037791⟩ := by decide +kernel
theorem chunk002_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 84 12 = some ⟨24669062874978718806211176488624676,323490128892317764270737909641402219⟩ := by decide +kernel
theorem chunk002_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 96 12 = some ⟨12901715209740686391269464525729467,171325058552950141364884141494069916⟩ := by decide +kernel
theorem chunk002_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 108 12 = some ⟨5865276389934649763623407566697170,78901692154873038755564493757562667⟩ := by decide +kernel
theorem chunk002_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 120 12 = some ⟨2348970965922441514212272845350358,31825369705027489646200733689570158⟩ := by decide +kernel
theorem chunk002_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 132 12 = some ⟨827496631595353390881288539004249,11268676251873073921546028102868187⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk002_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 120 12 12 chunk002_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 108 12 24 chunk002_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 96 12 36 chunk002_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 84 12 48 chunk002_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 72 12 60 chunk002_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 60 12 72 chunk002_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 48 12 84 chunk002_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 36 12 96 chunk002_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 24 12 108 chunk002_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 12 12 120 chunk002_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 2 0 12 132 chunk002_00 h01
  exact h00
theorem chunk003_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 0 12 = some ⟨10371217380534250789965682596893888,116323315657004668540970590302012076⟩ := by decide +kernel
theorem chunk003_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 12 12 = some ⟨80374385632955641652284947246536618,608598188367591475827894885402299974⟩ := by decide +kernel
theorem chunk003_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 24 12 = some ⟨184251774233301351082689799042264726,1281599471834854162265761216602415963⟩ := by decide +kernel
theorem chunk003_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 36 12 = some ⟨258564661515321030121411052199702183,1754060132792248234324000344760700027⟩ := by decide +kernel
theorem chunk003_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 48 12 = some ⟨272999064449647854205440484311076463,1844651405523164188848497020529868431⟩ := by decide +kernel
theorem chunk003_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 60 12 = some ⟨230887334975049489885670576747332217,1572786298004893704068566968424642794⟩ := by decide +kernel
theorem chunk003_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 72 12 = some ⟨163877366842745898344279372468092910,1115619771736280990073811122228650080⟩ := by decide +kernel
theorem chunk003_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 84 12 = some ⟨98600549197886823278127877423462318,679189782288703616530335321202003594⟩ := by decide +kernel
theorem chunk003_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 96 12 = some ⟨51379243649523859063371551834094086,354930121630469309751720181266755150⟩ := by decide +kernel
theorem chunk003_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 108 12 = some ⟨23243462613471583992672665592481496,161457264300524985607432240784493746⟩ := by decide +kernel
theorem chunk003_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 120 12 = some ⟨9215883645001659168095301347939494,64179737219263235992514298952222516⟩ := by decide +kernel
theorem chunk003_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 132 12 = some ⟨3237020984324438093260838502980159,22338559254756076662336762338798619⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk003_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 120 12 12 chunk003_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 108 12 24 chunk003_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 96 12 36 chunk003_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 84 12 48 chunk003_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 72 12 60 chunk003_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 60 12 72 chunk003_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 48 12 84 chunk003_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 36 12 96 chunk003_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 24 12 108 chunk003_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 12 12 120 chunk003_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 3 0 12 132 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
