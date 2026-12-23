import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk018_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 0 12 = some ⟨24806535352070706743856856274117675400,79612352505191970257281364371775524645⟩ := by decide +kernel
theorem chunk018_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 12 12 = some ⟨44623115806054456608977712528205238996,83785736188372779445508463966201175608⟩ := by decide +kernel
theorem chunk018_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 24 12 = some ⟨8223507179374471705442616050852598312,18193258366371540586339526837868259698⟩ := by decide +kernel
theorem chunk018_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 36 12 = some ⟨285926910745576142171717208968545237,1148447251399915161291572396851067021⟩ := by decide +kernel
theorem chunk018_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 48 12 = some ⟨2711738082974496655211670261805315,19206665806426384673031153363330668⟩ := by decide +kernel
theorem chunk018_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 60 12 = some ⟨7533554098710201136048456239219,93223733113668353154382372792883⟩ := by decide +kernel
theorem chunk018_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 72 12 = some ⟨6359406925017412841451655341,135309287252129863968969240956⟩ := by decide +kernel
theorem chunk018_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 84 12 = some ⟨1605627792541196852340709,60103639249518843031469345⟩ := by decide +kernel
theorem chunk018_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 96 12 = some ⟨123765851662462320431,7945709313953008856038⟩ := by decide +kernel
theorem chunk018_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 108 12 = some ⟨2848865351840787,323126791366640062⟩ := by decide +kernel

theorem row018 : row 18 = some (R 18) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk018_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 96 12 12 chunk018_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 84 12 24 chunk018_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 72 12 36 chunk018_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 60 12 48 chunk018_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 48 12 60 chunk018_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 36 12 72 chunk018_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 24 12 84 chunk018_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 12 12 96 chunk018_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 18 0 12 108 chunk018_00 h01
  exact h00
theorem chunk019_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 0 12 = some ⟨22772176763430231633829332756021269434,75455722993226204999184210006510369158⟩ := by decide +kernel
theorem chunk019_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 12 12 = some ⟨41370110165628496748182632525449407709,81223995994898228404881905215041527320⟩ := by decide +kernel
theorem chunk019_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 24 12 = some ⟨8031020913737637727813431853025177803,17273388438997873784535296971869649504⟩ := by decide +kernel
theorem chunk019_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 36 12 = some ⟨277413359219381666936204887727668038,1098095496103587887553390587146776291⟩ := by decide +kernel
theorem chunk019_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 48 12 = some ⟨2635396472316842511839838823194177,18360801937599129737668868088106274⟩ := by decide +kernel
theorem chunk019_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 60 12 = some ⟨7204589657769415059327083131993,89333187837353124734669598131623⟩ := by decide +kernel
theorem chunk019_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 72 12 = some ⟨5945552393390039975674285617,130730614956378118594697594228⟩ := by decide +kernel
theorem chunk019_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 84 12 = some ⟨1500458892710073867278562,57772261714308776120613461⟩ := by decide +kernel
theorem chunk019_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 96 12 = some ⟨114800740198666361458,7777582836647374662792⟩ := by decide +kernel
theorem chunk019_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 108 12 = some ⟨2612488490082997,313201549794052454⟩ := by decide +kernel

theorem row019 : row 19 = some (R 19) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk019_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 96 12 12 chunk019_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 84 12 24 chunk019_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 72 12 36 chunk019_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 60 12 48 chunk019_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 48 12 60 chunk019_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 36 12 72 chunk019_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 24 12 84 chunk019_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 12 12 96 chunk019_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 19 0 12 108 chunk019_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
