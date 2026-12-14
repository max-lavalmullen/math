import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk046_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 0 12 = some ⟨5147267677431377582961207938021488526,16361672252079922381524951332173462484⟩ := by decide +kernel
theorem chunk046_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 12 12 = some ⟨31470755316706727713954545048797011826,67478923754182435114526534398660704699⟩ := by decide +kernel
theorem chunk046_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 24 12 = some ⟨57566225805478711818902542495158347474,101082463629818515036381609962036922893⟩ := by decide +kernel
theorem chunk046_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 36 12 = some ⟨65767785999438624874585980169838243555,104344348450117559283273125788010131676⟩ := by decide +kernel
theorem chunk046_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 48 12 = some ⟨56358921200859039966400401108086660060,84054415754506362306321221889534457739⟩ := by decide +kernel
theorem chunk046_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 60 12 = some ⟨38323590201294453904582670853438577617,54602089210162264741285720905185877900⟩ := by decide +kernel
theorem chunk046_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 72 12 = some ⟨21237080446072824676522431629999370623,28984456167399605989117413342105306268⟩ := by decide +kernel
theorem chunk046_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 84 12 = some ⟨9350636167734348533721352731681995236,13419048773399635314528572696053778178⟩ := by decide +kernel
theorem chunk046_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 96 12 = some ⟨3378895505285470765746089794819795258,5459953745564338265212579023495788262⟩ := by decide +kernel
theorem chunk046_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 108 12 = some ⟨1053439550090716388117005801699085647,1913445127430028886860245094966069607⟩ := by decide +kernel
theorem chunk046_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 120 12 = some ⟨287401230110362052253344479009558857,584127557687459609717730209780139826⟩ := by decide +kernel
theorem chunk046_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 132 12 = some ⟨69131303462027668281141920883700312,156591977921261775777586845705137075⟩ := by decide +kernel

theorem row046 : row 46 = some (R 46) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk046_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 120 12 12 chunk046_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 108 12 24 chunk046_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 96 12 36 chunk046_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 84 12 48 chunk046_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 72 12 60 chunk046_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 60 12 72 chunk046_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 48 12 84 chunk046_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 36 12 96 chunk046_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 24 12 108 chunk046_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 12 12 120 chunk046_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 46 0 12 132 chunk046_00 h01
  exact h00
theorem chunk047_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 0 12 = some ⟨4922044383864108653844849227531606551,15823101871250376964009001899299852413⟩ := by decide +kernel
theorem chunk047_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 12 12 = some ⟨30051112982703204398832695959195816981,65056706550317375846648461492801043159⟩ := by decide +kernel
theorem chunk047_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 24 12 = some ⟨55015830175916106366365569208152495857,98087892359917788019099710499244100917⟩ := by decide +kernel
theorem chunk047_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 36 12 = some ⟨63305481643959387096965908484522209622,102054008274451350439840615336307912492⟩ := by decide +kernel
theorem chunk047_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 48 12 = some ⟨54482265892131558749269269358461460673,82848575047870225215639790240607021908⟩ := by decide +kernel
theorem chunk047_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 60 12 = some ⟨37083074955413611923620451487505081543,53964284537494773216316480857203809478⟩ := by decide +kernel
theorem chunk047_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 72 12 = some ⟨20566350881729605972417087097084201339,28617224532111232686512116943388282957⟩ := by decide +kernel
theorem chunk047_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 84 12 = some ⟨9129091031316211069431118203603210323,13066959455337373140642225897585047925⟩ := by decide +kernel
theorem chunk047_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 96 12 = some ⟨3275653306088164396613150360759086802,5294686118226744893533081216934551800⟩ := by decide +kernel
theorem chunk047_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 108 12 = some ⟨1017082341818419189251618169726374960,1847549972229091452270714426675833626⟩ := by decide +kernel
theorem chunk047_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 120 12 = some ⟨275770746557693921741110011951143625,561151339675073678980494619451831972⟩ := by decide +kernel
theorem chunk047_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 132 12 = some ⟨65862303694155934386027662541596146,149741262482886786218067233801213973⟩ := by decide +kernel

theorem row047 : row 47 = some (R 47) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk047_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 120 12 12 chunk047_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 108 12 24 chunk047_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 96 12 36 chunk047_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 84 12 48 chunk047_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 72 12 60 chunk047_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 60 12 72 chunk047_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 48 12 84 chunk047_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 36 12 96 chunk047_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 24 12 108 chunk047_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 12 12 120 chunk047_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 47 0 12 132 chunk047_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
