import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk052_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 0 12 = some ⟨3711333850531071745938136676225042390,12629959227857161376299138114305430557⟩ := by decide +kernel
theorem chunk052_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 12 12 = some ⟨22577990392136636561322550928442530309,51915891881549522843627539344499811103⟩ := by decide +kernel
theorem chunk052_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 24 12 = some ⟨42385873488059204075166929497080144466,81022436714733930934586845665888596240⟩ := by decide +kernel
theorem chunk052_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 36 12 = some ⟨50637050578028884037057926784858565922,88657389216258320166428716604790114949⟩ := by decide +kernel
theorem chunk052_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 48 12 = some ⟨45056887614394095876743258722798842337,74702824644655872827844846435836292713⟩ := by decide +kernel
theorem chunk052_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 60 12 = some ⟨31108559158004498638761521307454102021,49374950984134870822967871454930367834⟩ := by decide +kernel
theorem chunk052_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 72 12 = some ⟨17172809747813640272765125413289017356,26108901678051741738507761117372625497⟩ := by decide +kernel
theorem chunk052_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 84 12 = some ⟨7782956459445032533630441968058092543,11308859092670624766789861136524975296⟩ := by decide +kernel
theorem chunk052_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 96 12 = some ⟨2804379969776766732811538741265627382,4347581440825673547724016920159529352⟩ := by decide +kernel
theorem chunk052_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 108 12 = some ⟨845894861659525059713658668228900415,1482265864328184701356317045566586377⟩ := by decide +kernel
theorem chunk052_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 120 12 = some ⟨222704500892331032640632249761811339,440503544390182028304795569642370491⟩ := by decide +kernel
theorem chunk052_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 132 12 = some ⟨51810493304856418660875096129366307,115076621766571102943654963647328177⟩ := by decide +kernel

theorem row052 : row 52 = some (R 52) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk052_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 120 12 12 chunk052_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 108 12 24 chunk052_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 96 12 36 chunk052_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 84 12 48 chunk052_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 72 12 60 chunk052_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 60 12 72 chunk052_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 48 12 84 chunk052_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 36 12 96 chunk052_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 24 12 108 chunk052_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 12 12 120 chunk052_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 52 0 12 132 chunk052_00 h01
  exact h00
theorem chunk053_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 0 12 = some ⟨3461080101864917943805023139761985120,11980307340507430433738904088086173435⟩ := by decide +kernel
theorem chunk053_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 12 12 = some ⟨21110821863021540933248243443472326018,49174826168477319541250787426255566753⟩ := by decide +kernel
theorem chunk053_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 24 12 = some ⟨39886879058009912279846303660850657924,77533533381833166519628982744070860071⟩ := by decide +kernel
theorem chunk053_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 36 12 = some ⟨48165401445759979543269483709482547418,85751745237057549481667977217462174840⟩ := by decide +kernel
theorem chunk053_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 48 12 = some ⟨43155576644714142755004476781116964849,72959841936412100105086525026440540896⟩ := by decide +kernel
theorem chunk053_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 60 12 = some ⟨29942537081681057451476328273904799468,48398656526370510225563672671901142210⟩ := by decide +kernel
theorem chunk053_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 72 12 = some ⟨16532148718315826775483915692411996616,25544744966474886377890444763253655108⟩ := by decide +kernel
theorem chunk053_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 84 12 = some ⟨7485970210038079063039615800813497155,11013404269186636835829411209197996110⟩ := by decide +kernel
theorem chunk053_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 96 12 = some ⟨2719632737477816584098872964857822426,4168252216574926255592701859837994464⟩ := by decide +kernel
theorem chunk053_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 108 12 = some ⟨814466717177168529249650585445540833,1415554096925661782978438815712899486⟩ := by decide +kernel
theorem chunk053_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 120 12 = some ⟨213202856172048674106145390565766510,418581095276125937508121504116518244⟩ := by decide +kernel
theorem chunk053_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 132 12 = some ⟨49274401544376148951832834348231446,108735626424152982289525744908235143⟩ := by decide +kernel

theorem row053 : row 53 = some (R 53) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk053_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 120 12 12 chunk053_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 108 12 24 chunk053_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 96 12 36 chunk053_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 84 12 48 chunk053_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 72 12 60 chunk053_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 60 12 72 chunk053_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 48 12 84 chunk053_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 36 12 96 chunk053_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 24 12 108 chunk053_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 12 12 120 chunk053_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 53 0 12 132 chunk053_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
