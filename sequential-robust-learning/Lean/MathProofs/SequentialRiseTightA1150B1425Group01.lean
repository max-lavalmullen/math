import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk002_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 0 12 = some ⟨-1990998340249113665351725258135515458,967715914727491787193268806864529086⟩ := by decide +kernel
theorem chunk002_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 12 12 = some ⟨-6778975287768737974310368444960319995,2886997354800284144488458649199792562⟩ := by decide +kernel
theorem chunk002_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 24 12 = some ⟨-5467908171466480669868889915734478408,2313521743864045840413878089461945087⟩ := by decide +kernel
theorem chunk002_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 36 12 = some ⟨-1715627411993954030655192104426373100,731580210334649985475297702476450004⟩ := by decide +kernel
theorem chunk002_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 48 12 = some ⟨-242828086175864509882084126757804493,105249528206746504457282225557655967⟩ := by decide +kernel
theorem chunk002_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 60 12 = some ⟨-16437199193253619019077968772134215,7401342760297426514998749975439376⟩ := by decide +kernel
theorem chunk002_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 72 12 = some ⟨-543513403085202336429120858564582,251067567456794577646690742890058⟩ := by decide +kernel
theorem chunk002_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 84 12 = some ⟨-9071162346908516778536550522467,4362121490718858485135933991548⟩ := by decide +kernel
theorem chunk002_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 96 12 = some ⟨-75777518006691623697202599680,37480422403430583511844312270⟩ := by decide +kernel
theorem chunk002_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 108 12 = some ⟨-325260726759943231901463546,167327545433075760192575642⟩ := by decide +kernel

theorem row002 : row 2 = some (R 2) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk002_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 96 12 12 chunk002_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 84 12 24 chunk002_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 72 12 36 chunk002_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 60 12 48 chunk002_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 48 12 60 chunk002_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 36 12 72 chunk002_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 24 12 84 chunk002_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 12 12 96 chunk002_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 2 0 12 108 chunk002_00 h01
  exact h00
theorem chunk003_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 0 12 = some ⟨-4268403396554614200430443291853764469,1638744528205133724499178363994122137⟩ := by decide +kernel
theorem chunk003_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 12 12 = some ⟨-14092934362998721827788922592346896463,4518731086094267239018602378742131343⟩ := by decide +kernel
theorem chunk003_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 24 12 = some ⟨-10786466021996173838897617781487916780,3316903863929244283913977453649861232⟩ := by decide +kernel
theorem chunk003_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 36 12 = some ⟨-3140770147260800195214366109477710011,1000704100412721581745065852600806794⟩ := by decide +kernel
theorem chunk003_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 48 12 = some ⟨-402121262066323239645050400813752162,130917001268642529964768344189300013⟩ := by decide +kernel
theorem chunk003_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 60 12 = some ⟨-24081225815564300806007961776277704,8279366231434192771864884883927071⟩ := by decide +kernel
theorem chunk003_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 72 12 = some ⟨-699227961950585112754638985376279,255177125396205162077777518125048⟩ := by decide +kernel
theorem chunk003_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 84 12 = some ⟨-10009139307779851498103454975048,3787560695955430889633178843836⟩ := by decide +kernel
theorem chunk003_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 96 12 = some ⟨-72315886412843715309998096590,28844070553936055547899141547⟩ := by decide +kernel
theorem chunk003_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 108 12 = some ⟨-267133121066606024599431222,111470619881985228061196490⟩ := by decide +kernel

theorem row003 : row 3 = some (R 3) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk003_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 96 12 12 chunk003_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 84 12 24 chunk003_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 72 12 36 chunk003_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 60 12 48 chunk003_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 48 12 60 chunk003_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 36 12 72 chunk003_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 24 12 84 chunk003_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 12 12 96 chunk003_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 3 0 12 108 chunk003_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
