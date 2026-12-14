import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk070_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 0 12 = some ⟨611937748170662217919650412295212404,2862748906906362822826948696823465096⟩ := by decide +kernel
theorem chunk070_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 12 12 = some ⟨3977799880896390631399832318927870823,12710834046238675910987253043193810699⟩ := by decide +kernel
theorem chunk070_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 24 12 = some ⟨9279357660772841072543333289035538705,25528032909203640421789198926683600473⟩ := by decide +kernel
theorem chunk070_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 36 12 = some ⟨14483037731671637066960544142482552082,37105236651967810293848312531563410755⟩ := by decide +kernel
theorem chunk070_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 48 12 = some ⟨15811837495929083766798721803904972690,38814287062164947461222118999177571619⟩ := by decide +kernel
theorem chunk070_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 60 12 = some ⟨12127105357600152716679137190150830418,28650064637290664915355686058654093995⟩ := by decide +kernel
theorem chunk070_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 72 12 = some ⟨6799749550800744029438009104571399474,15319334677605262287820520138261267454⟩ := by decide +kernel
theorem chunk070_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 84 12 = some ⟨2953771578733087542631533045564493584,6272414669102111599514495997866677774⟩ := by decide +kernel
theorem chunk070_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 96 12 = some ⟨1057256127601948875411701290315438866,2088082548129943642296091268050871039⟩ := by decide +kernel
theorem chunk070_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 108 12 = some ⟨324397541722813334423473598666727317,589206353134126129709250153612737754⟩ := by decide +kernel
theorem chunk070_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 120 12 = some ⟨85852959689536979751619159734705133,146979060612191100629037364493931499⟩ := by decide +kernel
theorem chunk070_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 132 12 = some ⟨18348168881546761971956566569353388,35051791157101412464304359633751944⟩ := by decide +kernel

theorem row070 : row 70 = some (R 70) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk070_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 120 12 12 chunk070_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 108 12 24 chunk070_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 96 12 36 chunk070_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 84 12 48 chunk070_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 72 12 60 chunk070_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 60 12 72 chunk070_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 48 12 84 chunk070_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 36 12 96 chunk070_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 24 12 108 chunk070_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 12 12 120 chunk070_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 70 0 12 132 chunk070_00 h01
  exact h00
theorem chunk071_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 0 12 = some ⟨534195265527446410168454748949570242,2558346554258335969657396196838034384⟩ := by decide +kernel
theorem chunk071_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 12 12 = some ⟨3500998269256072689938941083785238738,11442742390251074251866895399613164054⟩ := by decide +kernel
theorem chunk071_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 24 12 = some ⟨8302732239021550308730163308468892958,23380989611796689625410419675596155786⟩ := by decide +kernel
theorem chunk071_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 36 12 = some ⟨13217786700331964231185412391361676555,34651672345460525409446577976433813626⟩ := by decide +kernel
theorem chunk071_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 48 12 = some ⟨14681646363356054682416998369851023582,36863425866414483976465383842227775656⟩ := by decide +kernel
theorem chunk071_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 60 12 = some ⟨11348379566128654282317675004601633068,27471565003866898145955828498827260806⟩ := by decide +kernel
theorem chunk071_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 72 12 = some ⟨6366587659132092694138031966973007146,14722538891603102142425137651664981226⟩ := by decide +kernel
theorem chunk071_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 84 12 = some ⟨2770065267450236756685491782621879170,6020017237171258433084263252768362884⟩ := by decide +kernel
theorem chunk071_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 96 12 = some ⟨988483993937883998112434825181801824,1996047913715799352367518474878624432⟩ := by decide +kernel
theorem chunk071_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 108 12 = some ⟨301453757113786444881156704170824209,559733511088128708633217114219738104⟩ := by decide +kernel
theorem chunk071_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 120 12 = some ⟨79949668424754998624661119075401845,137696341340682028732961534705977130⟩ := by decide +kernel
theorem chunk071_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 132 12 = some ⟨17245880865626090264853347745141946,32384456223161914519409893842701912⟩ := by decide +kernel

theorem row071 : row 71 = some (R 71) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk071_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 120 12 12 chunk071_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 108 12 24 chunk071_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 96 12 36 chunk071_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 84 12 48 chunk071_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 72 12 60 chunk071_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 60 12 72 chunk071_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 48 12 84 chunk071_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 36 12 96 chunk071_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 24 12 108 chunk071_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 12 12 120 chunk071_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 71 0 12 132 chunk071_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
