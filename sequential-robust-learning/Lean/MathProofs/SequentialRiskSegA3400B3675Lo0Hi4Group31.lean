import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk062_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 0 12 = some ⟨1582209943695717177801848044977424407,6288139388819997725706649961364969568⟩ := by decide +kernel
theorem chunk062_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 12 12 = some ⟨9841015394218503988906657475506590751,26576949369052117894536052460195602033⟩ := by decide +kernel
theorem chunk062_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 24 12 = some ⟨20345388538064578870890032607661640972,46758345935482644829087327525279055412⟩ := by decide +kernel
theorem chunk062_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 36 12 = some ⟨27551992179790605589524914516184178776,58772398588319451181078098783497197643⟩ := by decide +kernel
theorem chunk062_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 48 12 = some ⟨26935543442795758869152874938290366698,54895789296619582021674375581631657216⟩ := by decide +kernel
theorem chunk062_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 60 12 = some ⟨19475595068380090968054454909891623361,38086090804348629231032582222449747433⟩ := by decide +kernel
theorem chunk062_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 72 12 = some ⟨10743663384969960067210844010206293845,20105214258698153403252495482169370070⟩ := by decide +kernel
theorem chunk062_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 84 12 = some ⟨4754356760557327694790066528718404943,8400908119581411561067702449106300007⟩ := by decide +kernel
theorem chunk062_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 96 12 = some ⟨1750355305869589185304820036795429951,2899609469205223546937254068788043785⟩ := by decide +kernel
theorem chunk062_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 108 12 = some ⟨540780978991610583337545064628183410,875183601298280005373256376554314851⟩ := by decide +kernel
theorem chunk062_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 120 12 = some ⟨135260651320945184386832237954398080,247206935666459871630045799125688341⟩ := by decide +kernel
theorem chunk062_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 132 12 = some ⟨29800526979124942662750974734583722,61893674400935120941859995486606690⟩ := by decide +kernel

theorem row062 : row 62 = some (R 62) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk062_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 120 12 12 chunk062_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 108 12 24 chunk062_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 96 12 36 chunk062_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 84 12 48 chunk062_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 72 12 60 chunk062_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 60 12 72 chunk062_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 48 12 84 chunk062_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 36 12 96 chunk062_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 24 12 108 chunk062_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 12 12 120 chunk062_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 62 0 12 132 chunk062_00 h01
  exact h00
theorem chunk063_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 0 12 = some ⟨1421960260093711683246062684766865735,5756397797697685821034147896052960446⟩ := by decide +kernel
theorem chunk063_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 12 12 = some ⟨8899592565116049247711964162951580220,24453435558687038198561506020958787742⟩ := by decide +kernel
theorem chunk063_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 24 12 = some ⟨18666173867651544284483001091188508318,43689328033206538545614728879992491503⟩ := by decide +kernel
theorem chunk063_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 36 12 = some ⟨25663679876508532196768645581635021833,55817276140829917562440880865314411133⟩ := by decide +kernel
theorem chunk063_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 48 12 = some ⟨25448145081705598014776835137498490956,52754271129114827297765912255038228055⟩ := by decide +kernel
theorem chunk063_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 60 12 = some ⟨18569061814954526391235710523005227840,36857472727556495845389118895756713925⟩ := by decide +kernel
theorem chunk063_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 72 12 = some ⟨10260288911089583966144442708342149537,19439806125018150509465822114513746746⟩ := by decide +kernel
theorem chunk063_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 84 12 = some ⟨4521149873635540941890451003096708889,8103236318028168569171272025156517611⟩ := by decide +kernel
theorem chunk063_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 96 12 = some ⟨1655557778764970646013260076807494261,2780390988550891560552237373324768648⟩ := by decide +kernel
theorem chunk063_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 108 12 = some ⟨515779984179437852951855274610690147,827357466946624675320770524179199694⟩ := by decide +kernel
theorem chunk063_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 120 12 = some ⟨129380229458386518751899248890393663,231317472749246132012962832955754056⟩ := by decide +kernel
theorem chunk063_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 132 12 = some ⟨28311545871523896646833854586646913,57719490395475183024003819075984173⟩ := by decide +kernel

theorem row063 : row 63 = some (R 63) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk063_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 120 12 12 chunk063_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 108 12 24 chunk063_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 96 12 36 chunk063_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 84 12 48 chunk063_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 72 12 60 chunk063_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 60 12 72 chunk063_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 48 12 84 chunk063_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 36 12 96 chunk063_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 24 12 108 chunk063_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 12 12 120 chunk063_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 63 0 12 132 chunk063_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
