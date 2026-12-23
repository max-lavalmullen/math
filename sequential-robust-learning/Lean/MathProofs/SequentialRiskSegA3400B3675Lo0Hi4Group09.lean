import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 0 12 = some ⟨2333058863444349376394254740559589098,7088022699665197218521575118048555162⟩ := by decide +kernel
theorem chunk018_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 12 12 = some ⟨16421382332823330163198347171654008507,35062431561262007078154318729515205754⟩ := by decide +kernel
theorem chunk018_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 24 12 = some ⟨35123693981478983107423650611426410428,61731999725088587334918643598292183121⟩ := by decide +kernel
theorem chunk018_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 36 12 = some ⟨43274307746141308751775833241379622626,71079493931867346658605285041615726099⟩ := by decide +kernel
theorem chunk018_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 48 12 = some ⟨38794600943871161925169988740406534799,62197953533864804450376616175530852428⟩ := by decide +kernel
theorem chunk018_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 60 12 = some ⟨27495434599696996305045159606739442048,44191271213771526599020594835346561795⟩ := by decide +kernel
theorem chunk018_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 72 12 = some ⟨16147026523518619332337560723903588884,26529212860068875344349835814044058153⟩ := by decide +kernel
theorem chunk018_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 84 12 = some ⟨8043933449476501865699737404435418823,13700844776283355052013011356724100906⟩ := by decide +kernel
theorem chunk018_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 96 12 = some ⟨3456045008384977863396794050093554202,6159682452004941320123576039452112046⟩ := by decide +kernel
theorem chunk018_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 108 12 = some ⟨1291000737386240698736731447136472621,2433949214582430253275358371420909148⟩ := by decide +kernel
theorem chunk018_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 120 12 = some ⟨422576658175716293542803305058103997,847591337235052370320442723653790378⟩ := by decide +kernel
theorem chunk018_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 132 12 = some ⟨121829700751907509891639258654782813,261139720926621006222305692386487938⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk018_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 120 12 12 chunk018_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 108 12 24 chunk018_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 96 12 36 chunk018_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 84 12 48 chunk018_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 72 12 60 chunk018_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 60 12 72 chunk018_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 48 12 84 chunk018_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 36 12 96 chunk018_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 24 12 108 chunk018_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 12 12 120 chunk018_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 18 0 12 132 chunk018_00 h01
  exact h00
theorem chunk019_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 0 12 = some ⟨2617499626926858111142971696275863265,7971732348885713263934308624268102713⟩ := by decide +kernel
theorem chunk019_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 12 12 = some ⟨18541689283704915787213212452461857654,38943661733819812571905057817074594740⟩ := by decide +kernel
theorem chunk019_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 24 12 = some ⟨39071839115858067274623360253557918202,67733917780753542983908051739934298018⟩ := by decide +kernel
theorem chunk019_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 36 12 = some ⟨48027750811136836272747570023795024976,76508359988687749842508151063279120645⟩ := by decide +kernel
theorem chunk019_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 48 12 = some ⟨42439248214946843110671089239769421593,66350259619630872030546690328706539420⟩ := by decide +kernel
theorem chunk019_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 60 12 = some ⟨29726875410432284509666109554180356186,46802078470895110698792983280182673402⟩ := by decide +kernel
theorem chunk019_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 72 12 = some ⟨17276070359715081807727325312886164697,27884208450879536956911162846616815507⟩ := by decide +kernel
theorem chunk019_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 84 12 = some ⟨8519062535313030016766854642065828286,14349346571483421774820668410025231226⟩ := by decide +kernel
theorem chunk019_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 96 12 = some ⟨3622663336470661920003793947892114849,6432374168704916718800533343473654244⟩ := by decide +kernel
theorem chunk019_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 108 12 = some ⟨1340654614758413569236841627410996661,2528927903412616422830792382847707701⟩ := by decide +kernel
theorem chunk019_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 120 12 = some ⟨435593490295231379373644226179693977,877109121056955831907071393258631272⟩ := by decide +kernel
theorem chunk019_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 132 12 = some ⟨124607477579983794399258796754539056,268929214337718909273977222315812125⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk019_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 120 12 12 chunk019_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 108 12 24 chunk019_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 96 12 36 chunk019_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 84 12 48 chunk019_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 72 12 60 chunk019_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 60 12 72 chunk019_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 48 12 84 chunk019_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 36 12 96 chunk019_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 24 12 108 chunk019_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 12 12 120 chunk019_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 19 0 12 132 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
