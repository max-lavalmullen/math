import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 0 12 = some ⟨6309407942262251597841907285890162150,18844415405623174410391655847914783170⟩ := by decide +kernel
theorem chunk038_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 12 12 = some ⟨39697834051976230371819458077200770546,80156273408435752244528380884140311787⟩ := by decide +kernel
theorem chunk038_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 24 12 = some ⟨72826054426702222775916483012253837673,118886778569541961537506853326099744697⟩ := by decide +kernel
theorem chunk038_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 36 12 = some ⟨81644634615683480894412348673760344451,117710118647477404133125802927838837986⟩ := by decide +kernel
theorem chunk038_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 48 12 = some ⟨68342007909640001597424036796485154414,91428176987395378707607867642961877713⟩ := by decide +kernel
theorem chunk038_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 60 12 = some ⟨45997087525528454232473572477929663574,58696605750731817544673611696603751445⟩ := by decide +kernel
theorem chunk038_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 72 12 = some ⟨24398715666280052483772957071909228869,33214566890319392395096781154495125331⟩ := by decide +kernel
theorem chunk038_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 84 12 = some ⟨10734866708873071190820116049192354500,16241858751869224369211723158471785589⟩ := by decide +kernel
theorem chunk038_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 96 12 = some ⟨4048431042161551145617776370288032773,6821881870942581327377343522527045899⟩ := by decide +kernel
theorem chunk038_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 108 12 = some ⟨1326124096332404809305674406767153483,2475637290512464240296229349523265935⟩ := by decide +kernel
theorem chunk038_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 120 12 = some ⟨379443229170967803908661623052571697,785715338483702733140791384277097191⟩ := by decide +kernel
theorem chunk038_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 132 12 = some ⟨95650757003768053976140832412430302,219216441087420528768886840519098174⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk038_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 120 12 12 chunk038_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 108 12 24 chunk038_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 96 12 36 chunk038_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 84 12 48 chunk038_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 72 12 60 chunk038_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 60 12 72 chunk038_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 48 12 84 chunk038_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 36 12 96 chunk038_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 24 12 108 chunk038_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 12 12 120 chunk038_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 38 0 12 132 chunk038_00 h01
  exact h00
theorem chunk039_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 0 12 = some ⟨6230715789394189903559458461344448302,18800241816109749663813119607002502066⟩ := by decide +kernel
theorem chunk039_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 12 12 = some ⟨39105726741547188344468435907067242057,79378559318149145714629467044198231746⟩ := by decide +kernel
theorem chunk039_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 24 12 = some ⟨71516735719011073114088466603192634815,117688836186561490461443911533302924880⟩ := by decide +kernel
theorem chunk039_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 36 12 = some ⟨80125715367480632173416594003503152528,116865423435796858607583340210115933766⟩ := by decide +kernel
theorem chunk039_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 48 12 = some ⟨67203656316418037217352628588870840894,91247381132677535292537648008377629075⟩ := by decide +kernel
theorem chunk039_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 60 12 = some ⟨45232148787121317269539144166457902174,58443828274951072105193942625107119044⟩ := by decide +kernel
theorem chunk039_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 72 12 = some ⟨24168807678942951625015480949935650122,32766941253401278530228690180765545565⟩ := by decide +kernel
theorem chunk039_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 84 12 = some ⟨10581273218892168859372661007765362127,16023809990281256102609030469669587045⟩ := by decide +kernel
theorem chunk039_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 96 12 = some ⟨3969692394354077665991903843244104613,6690764372244461247326245511331608223⟩ := by decide +kernel
theorem chunk039_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 108 12 = some ⟨1291007815792970619222257142723443467,2422637670589940723048723718549407992⟩ := by decide +kernel
theorem chunk039_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 120 12 = some ⟨367249753175453722607381866370720271,763999384982772068441205577238168735⟩ := by decide +kernel
theorem chunk039_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 132 12 = some ⟨92102014371364088525871765971362213,212195228738077970134053436547520008⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk039_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 120 12 12 chunk039_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 108 12 24 chunk039_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 96 12 36 chunk039_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 84 12 48 chunk039_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 72 12 60 chunk039_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 60 12 72 chunk039_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 48 12 84 chunk039_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 36 12 96 chunk039_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 24 12 108 chunk039_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 12 12 120 chunk039_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 39 0 12 132 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
