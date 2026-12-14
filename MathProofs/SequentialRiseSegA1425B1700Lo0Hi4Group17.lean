import MathProofs.SequentialRiseSegA1425B1700Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1425B1700
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk034_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 0 12 = some ⟨-45909895979083710270189293576385228940,13763947045874702137143697079274096342⟩ := by decide +kernel
theorem chunk034_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 12 12 = some ⟨-169511729757577856565766430612572788778,43091270081488813253878260022284000219⟩ := by decide +kernel
theorem chunk034_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 24 12 = some ⟨-199108347267958801156966397422326276012,29361008124427375042083493256240696393⟩ := by decide +kernel
theorem chunk034_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 36 12 = some ⟨-142402716939691311467800087220285562677,-11205506637535172634011324289887811143⟩ := by decide +kernel
theorem chunk034_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 48 12 = some ⟨-75965385284425758557329162983381375807,-15060493496245055309252266485491419647⟩ := by decide +kernel
theorem chunk034_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 60 12 = some ⟨-26951507291091876500812921811583143106,-5995724095589958148446617827464506971⟩ := by decide +kernel
theorem chunk034_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 72 12 = some ⟨-6674263841339170989649806609362105060,-1447206029722516011578815775536081033⟩ := by decide +kernel
theorem chunk034_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 84 12 = some ⟨-1224849758496099628776528608830121575,-245883347494246547405839324372769065⟩ := by decide +kernel
theorem chunk034_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 96 12 = some ⟨-177004579884888397988147112019600294,-31840324049902723596360260636958282⟩ := by decide +kernel
theorem chunk034_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 108 12 = some ⟨-20644979166469302100958741643564948,-3316898592719568332310337893350716⟩ := by decide +kernel

theorem row034 : row 34 = some (R 34) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk034_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 96 12 12 chunk034_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 84 12 24 chunk034_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 72 12 36 chunk034_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 60 12 48 chunk034_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 48 12 60 chunk034_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 36 12 72 chunk034_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 24 12 84 chunk034_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 12 12 96 chunk034_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 34 0 12 108 chunk034_00 h01
  exact h00
theorem chunk035_00 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 0 12 = some ⟨-44746732985712985208161214443497827747,20863797464025366096505517182133758771⟩ := by decide +kernel
theorem chunk035_01 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 12 12 = some ⟨-161849365234464403178975318452888848378,69950552086934880507710545411234633109⟩ := by decide +kernel
theorem chunk035_02 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 24 12 = some ⟨-190537066198493231694288054226889597918,55843115940303279604383644395672875575⟩ := by decide +kernel
theorem chunk035_03 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 36 12 = some ⟨-137887453885432317923106755176841146993,-2023384969974571491997629599100428645⟩ := by decide +kernel
theorem chunk035_04 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 48 12 = some ⟨-75219052952234042686456284732736340545,-14002199794266249173733105979210651076⟩ := by decide +kernel
theorem chunk035_05 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 60 12 = some ⟨-26938112938550797915438216841035134641,-5953422555336603691812851312836454462⟩ := by decide +kernel
theorem chunk035_06 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 72 12 = some ⟨-6617463781930036468731255493261522028,-1437845351481687763684568828485217789⟩ := by decide +kernel
theorem chunk035_07 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 84 12 = some ⟨-1197189552961510314217018067253280755,-241740933762981370156267856987738811⟩ := by decide +kernel
theorem chunk035_08 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 96 12 = some ⟨-169303138833355206819287937135893605,-30620906267984072007415001889419843⟩ := by decide +kernel
theorem chunk035_09 : segmentJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 108 12 = some ⟨-19358410286237763871514006952180359,-3098834871027741647640621807321400⟩ := by decide +kernel

theorem row035 : row 35 = some (R 35) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h09 := chunk035_09
  have h08 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 96 12 12 chunk035_08 h09
  have h07 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 84 12 24 chunk035_07 h08
  have h06 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 72 12 36 chunk035_06 h07
  have h05 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 60 12 48 chunk035_05 h06
  have h04 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 48 12 60 chunk035_04 h05
  have h03 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 36 12 72 chunk035_03 h04
  have h02 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 24 12 84 chunk035_02 h03
  have h01 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 12 12 96 chunk035_01 h02
  have h00 := segmentJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 40 120 35 0 12 108 chunk035_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1425B1700
