import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk028_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 0 12 = some ⟨5310471703957183584610542260087815254,15451072047081538670470152761669248203⟩ := by decide +kernel
theorem chunk028_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 12 12 = some ⟨35389278527456127102746202496894403119,70199640056110848358524705985876629013⟩ := by decide +kernel
theorem chunk028_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 24 12 = some ⟨68791506999934250701709200680121581686,110342271974488526469685989716640750432⟩ := by decide +kernel
theorem chunk028_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 36 12 = some ⟨80172217540407860424320261089444339740,111040869494649506271004015073974133652⟩ := by decide +kernel
theorem chunk028_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 48 12 = some ⟨67635781484263450823784315729192796306,87916269797211215701977698404942661307⟩ := by decide +kernel
theorem chunk028_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 60 12 = some ⟨43864544923357869540856161124126600463,59943810232551408523351284647437383209⟩ := by decide +kernel
theorem chunk028_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 72 12 = some ⟨23747216477247539267616771981684254355,34757272919502217824027337764325870100⟩ := by decide +kernel
theorem chunk028_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 84 12 = some ⟨10960632812050974439643490856688898487,17384848301023897191000280162157844061⟩ := by decide +kernel
theorem chunk028_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 96 12 = some ⟨4374157188402296654335667491321950740,7545368744164694320657735378216083063⟩ := by decide +kernel
theorem chunk028_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 108 12 = some ⟨1521661643991134101880518672846137568,2864299294345313690304415425220804158⟩ := by decide +kernel
theorem chunk028_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 120 12 = some ⟨463844442490314034543362895002917683,954415784087384064925109571969334447⟩ := by decide +kernel
theorem chunk028_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 132 12 = some ⟨124556921497931371443458282105795935,279492115533091406052696408723708259⟩ := by decide +kernel

theorem row028 : row 28 = some (R 28) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk028_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 120 12 12 chunk028_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 108 12 24 chunk028_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 96 12 36 chunk028_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 84 12 48 chunk028_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 72 12 60 chunk028_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 60 12 72 chunk028_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 48 12 84 chunk028_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 36 12 96 chunk028_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 24 12 108 chunk028_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 12 12 120 chunk028_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 28 0 12 132 chunk028_00 h01
  exact h00
theorem chunk029_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 0 12 = some ⟨5534533209047419983869398075371934139,16138003665059271645549952310008617143⟩ := by decide +kernel
theorem chunk029_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 12 12 = some ⟨36671334750407374924297551102689652805,72717350733000462688416908535472924117⟩ := by decide +kernel
theorem chunk029_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 24 12 = some ⟨70782727174741926131407440795978002006,113264842165718419447657329469355797353⟩ := by decide +kernel
theorem chunk029_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 36 12 = some ⟨81890645094432171928093039997856102280,113475648538110723392893720603675443035⟩ := by decide +kernel
theorem chunk029_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 48 12 = some ⟨69067085357947888968667131828609624766,88897276383912102349386154839688577551⟩ := by decide +kernel
theorem chunk029_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 60 12 = some ⟨44737566055315003184564125883080618769,60389483070144007238689693687641354541⟩ := by decide +kernel
theorem chunk029_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 72 12 = some ⟨24059283725391764440814846017878345737,34952452230068861326957585887663699337⟩ := by decide +kernel
theorem chunk029_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 84 12 = some ⟨11053936944915925504303518441126762831,17438299798490860335319585807938023744⟩ := by decide +kernel
theorem chunk029_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 96 12 = some ⟨4388961664867485466776617449412758984,7553103091275951457828093339113753200⟩ := by decide +kernel
theorem chunk029_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 108 12 = some ⟨1515439472483421735074697517203558132,2852891729404445022621129738762092969⟩ := by decide +kernel
theorem chunk029_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 120 12 = some ⟨458455102077127710093186233518628541,945367444407099052067922756729020659⟩ := by decide +kernel
theorem chunk029_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 132 12 = some ⟨122474598755733922957854816047094398,275869061695314569223694439900780342⟩ := by decide +kernel

theorem row029 : row 29 = some (R 29) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk029_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 120 12 12 chunk029_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 108 12 24 chunk029_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 96 12 36 chunk029_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 84 12 48 chunk029_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 72 12 60 chunk029_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 60 12 72 chunk029_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 48 12 84 chunk029_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 36 12 96 chunk029_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 24 12 108 chunk029_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 12 12 120 chunk029_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 29 0 12 132 chunk029_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
