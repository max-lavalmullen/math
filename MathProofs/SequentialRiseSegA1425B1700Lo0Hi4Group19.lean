import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk038_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 0 12 = some ⟨-37288965149771818664223822410981262155,46473731271455704753107919215161512144⟩ := by decide +kernel
theorem chunk038_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 12 12 = some ⟨-121781536742440548203896131643089689194,168541957035419748554887725866759271854⟩ := by decide +kernel
theorem chunk038_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 24 12 = some ⟨-145454859588977655645347492121300376631,155895312950843448000175347870038423665⟩ := by decide +kernel
theorem chunk038_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 36 12 = some ⟨-117713559234362177891148646766964321027,40083097065156760942669244140250554416⟩ := by decide +kernel
theorem chunk038_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 48 12 = some ⟨-71529639356419006296758834257705360547,-8903884366961459312629722475622602684⟩ := by decide +kernel
theorem chunk038_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 60 12 = some ⟨-27066452636683412901517285495170633438,-5729809472636665981889656448122597159⟩ := by decide +kernel
theorem chunk038_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 72 12 = some ⟨-6564339143189407742364137658596163039,-1428823995183619175015817027677796272⟩ := by decide +kernel
theorem chunk038_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 84 12 = some ⟨-1132924040269677715053166548373736984,-228467040401726865748178687988921602⟩ := by decide +kernel
theorem chunk038_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 96 12 = some ⟨-150589758883654271004448906327208935,-27103635758532557192020250971196330⟩ := by decide +kernel
theorem chunk038_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 108 12 = some ⟨-16110698350981193674149834266732355,-2537978683233899833640493165159999⟩ := by decide +kernel

theorem row038 : row 38 = some (R 38) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk038_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 96 12 12 chunk038_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 84 12 24 chunk038_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 72 12 36 chunk038_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 60 12 48 chunk038_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 48 12 60 chunk038_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 36 12 72 chunk038_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 24 12 84 chunk038_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 12 12 96 chunk038_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 38 0 12 108 chunk038_00 h01
  exact h00
theorem chunk039_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 0 12 = some ⟨-33651831073386743481183488954207526802,56813473345184483473059626858399334683⟩ := by decide +kernel
theorem chunk039_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 12 12 = some ⟨-103121013874619760098864318227938256048,207269928692964456258213204385291778074⟩ := by decide +kernel
theorem chunk039_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 24 12 = some ⟨-124342642541615155967539819989676241140,196579965778428566763460725379187560356⟩ := by decide +kernel
theorem chunk039_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 36 12 = some ⟨-108345608843233374780258255884154636587,59169248620094267880704545878070976828⟩ := by decide +kernel
theorem chunk039_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 48 12 = some ⟨-69941039279819898252196382218590345335,-6213954474752058315923961744904575605⟩ := by decide +kernel
theorem chunk039_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 60 12 = some ⟨-27220515289731876027717700271409212930,-5604333559849676493515307413914197834⟩ := by decide +kernel
theorem chunk039_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 72 12 = some ⟨-6597815234180760090274793444381856295,-1428119022283554681620347441808985368⟩ := by decide +kernel
theorem chunk039_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 84 12 = some ⟨-1121560627609101585920907722061199331,-225177375207519490724030948544707314⟩ := by decide +kernel
theorem chunk039_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 96 12 = some ⟨-146228326154490987103660144560731478,-26178249304020597927855577337102530⟩ := by decide +kernel
theorem chunk039_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 108 12 = some ⟨-15253076815335422290840957285602857,-2390502551818624065408572168791012⟩ := by decide +kernel

theorem row039 : row 39 = some (R 39) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk039_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 96 12 12 chunk039_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 84 12 24 chunk039_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 72 12 36 chunk039_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 60 12 48 chunk039_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 48 12 60 chunk039_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 36 12 72 chunk039_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 24 12 84 chunk039_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 12 12 96 chunk039_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 39 0 12 108 chunk039_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
