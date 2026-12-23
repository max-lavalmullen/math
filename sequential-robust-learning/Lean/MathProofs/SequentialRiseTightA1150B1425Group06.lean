import MathProofs.SequentialRiseTightA1150B1425Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1150B1425
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk012_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 0 12 = some ⟨-111296732930119720803073478405286127455,-11618265671660619325492688469508773795⟩ := by decide +kernel
theorem chunk012_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 12 12 = some ⟨-230410911969612995970881465551267341534,-28713397478931476214413135705405543159⟩ := by decide +kernel
theorem chunk012_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 24 12 = some ⟨-82616417920449207975076420917632463501,-6231342824509594882088337896564911892⟩ := by decide +kernel
theorem chunk012_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 36 12 = some ⟨-8275315418751373525948452689675993762,-333515742324237895879051509069834363⟩ := by decide +kernel
theorem chunk012_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 48 12 = some ⟨-311420777917864720936160727577838484,-6749780065269617821684097723010249⟩ := by decide +kernel
theorem chunk012_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 60 12 = some ⟨-5257831334802179057818328611765777,-61752872333681521071832241471938⟩ := by decide +kernel
theorem chunk012_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 72 12 = some ⟨-43448205130683559621647286729758,-278401983640217265340117272729⟩ := by decide +kernel
theorem chunk012_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 84 12 = some ⟨-182262925716824973711973925294,-645880435634662478746054864⟩ := by decide +kernel
theorem chunk012_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 96 12 = some ⟨-395156438555952816580904043,-774425730643999685677820⟩ := by decide +kernel
theorem chunk012_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 108 12 = some ⟨-447792516311193311586712,-480130334037029707949⟩ := by decide +kernel

theorem row012 : row 12 = some (R 12) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk012_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 96 12 12 chunk012_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 84 12 24 chunk012_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 72 12 36 chunk012_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 60 12 48 chunk012_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 48 12 60 chunk012_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 36 12 72 chunk012_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 24 12 84 chunk012_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 12 12 96 chunk012_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 12 0 12 108 chunk012_00 h01
  exact h00
theorem chunk013_00 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 0 12 = some ⟨-134567919233744081013990524168508414086,-14118663132334395954287801430135405622⟩ := by decide +kernel
theorem chunk013_01 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 12 12 = some ⟨-261873040090452120716873396675009772645,-34236886483736640721577761591477454696⟩ := by decide +kernel
theorem chunk013_02 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 24 12 = some ⟨-87496473050607024390335980389702917911,-7175990493608994267719500255734352490⟩ := by decide +kernel
theorem chunk013_03 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 36 12 = some ⟨-7880797683063163871714263822215254839,-354899439785937096578270904274108244⟩ := by decide +kernel
theorem chunk013_04 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 48 12 = some ⟨-262547372014578871297534119403631985,-6545586435039652063233321905835147⟩ := by decide +kernel
theorem chunk013_05 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 60 12 = some ⟨-3914493620769480449808388305696929,-55132720170250426377573047273597⟩ := by decide +kernel
theorem chunk013_06 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 72 12 = some ⟨-28574491834420840562903439311163,-231176129328783778687882872899⟩ := by decide +kernel
theorem chunk013_07 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 84 12 = some ⟨-106337109994901238073239174925,-498273453517682371081625362⟩ := by decide +kernel
theorem chunk013_08 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 96 12 = some ⟨-205168291302780149176265542,-562900756175691310894561⟩ := by decide +kernel
theorem chunk013_09 : sharedJetChunk 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 108 12 = some ⟨-206209676767463637473669,-333153200007895812603⟩ := by decide +kernel

theorem row013 : row 13 = some (R 13) := by
  unfold row
  rw [← sharedJetRow_of_whole_chunk]
  have h09 := chunk013_09
  have h08 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 96 12 12 chunk013_08 h09
  have h07 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 84 12 24 chunk013_07 h08
  have h06 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 72 12 36 chunk013_06 h07
  have h05 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 60 12 48 chunk013_05 h06
  have h04 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 48 12 60 chunk013_04 h05
  have h03 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 36 12 72 chunk013_03 h04
  have h02 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 24 12 84 chunk013_02 h03
  have h01 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 12 12 96 chunk013_01 h02
  have h00 := sharedJetChunk_append 1 true (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 120 13 0 12 108 chunk013_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1150B1425
