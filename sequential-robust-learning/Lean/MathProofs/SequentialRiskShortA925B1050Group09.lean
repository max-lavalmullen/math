import MathProofs.SequentialRiskShortA925B1050Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 0 10 = some ⟨27966370001796742245671787963057155933,173384590588099893140041185890189739309⟩ := by decide +kernel
theorem chunk018_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 10 10 = some ⟨6464061544007447886591336698304212622,53964002506541981698512114384456292857⟩ := by decide +kernel
theorem chunk018_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 20 10 = some ⟨4514041734798543193107183453752180,219036339946460313232396022339548984⟩ := by decide +kernel
theorem chunk018_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 30 10 = some ⟨788990896532436139569589055,49125980850879265555688028740880⟩ := by decide +kernel
theorem chunk018_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 40 10 = some ⟨0,1667986772404716416938385595⟩ := by decide +kernel
theorem chunk018_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 50 10 = some ⟨0,9736755115765060004149⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk018_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 40 10 10 chunk018_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 30 10 20 chunk018_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 20 10 30 chunk018_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 10 10 40 chunk018_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 18 0 10 50 chunk018_00 h01
  exact h00
theorem chunk019_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 0 10 = some ⟨40302409076360110148276618310903561336,202762706247214326947815674059127676168⟩ := by decide +kernel
theorem chunk019_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 10 10 = some ⟨9322720831750234985435608041786734998,64514737042042966580870586502720355940⟩ := by decide +kernel
theorem chunk019_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 20 10 = some ⟨6239739142289226189741347277642995,228338381196578964262976113900966222⟩ := by decide +kernel
theorem chunk019_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 30 10 = some ⟨24168195905242181461959105384,40960961492850469782025289701418⟩ := by decide +kernel
theorem chunk019_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 40 10 = some ⟨0,1126922600005118960109273258⟩ := by decide +kernel
theorem chunk019_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 50 10 = some ⟨0,5165154923304958695108⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h05 := chunk019_05
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 40 10 10 chunk019_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 30 10 20 chunk019_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 20 10 30 chunk019_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 10 10 40 chunk019_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 60 19 0 10 50 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA925B1050
