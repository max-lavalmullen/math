import MathProofs.SequentialRiseShortA1050B1150Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 0 12 = some ⟨-74451921781646895456025547521162831456,3690945369722278849285956664226713389⟩ := by decide +kernel
theorem chunk010_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 12 12 = some ⟨-108322575540107715420693717061019776563,-6285191461169937065350202498488221993⟩ := by decide +kernel
theorem chunk010_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 24 12 = some ⟨-18012025084154550201810011483418707453,-479988839999320862386545413750696853⟩ := by decide +kernel
theorem chunk010_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 36 12 = some ⟨-589278308259878882139311633127571371,1928854718631914240145106091234957⟩ := by decide +kernel
theorem chunk010_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 48 12 = some ⟨-5312073940944305672968265210188892,337403348098166016358323825382606⟩ := by decide +kernel
theorem chunk010_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 60 12 = some ⟨-15477054343818664252923814123026,2117500901240983779395231745400⟩ := by decide +kernel
theorem chunk010_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 72 12 = some ⟨-15412883664656248034485319656,3038278293280316049975043861⟩ := by decide +kernel
theorem chunk010_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 84 12 = some ⟨-5474360811389762254428087,1418720273759414956908318⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk010_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 72 12 12 chunk010_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 60 12 24 chunk010_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 48 12 36 chunk010_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 36 12 48 chunk010_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 24 12 60 chunk010_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 12 12 72 chunk010_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 10 0 12 84 chunk010_00 h01
  exact h00
theorem chunk011_00 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 0 12 = some ⟨-97543310512948415547213896433642101217,1064092314912128839289080953653479863⟩ := by decide +kernel
theorem chunk011_01 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 12 12 = some ⟨-131594314252291957658803717384941110312,-11957611331184706551505189400953783234⟩ := by decide +kernel
theorem chunk011_02 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 24 12 = some ⟨-19307036561742775496809531954963664526,-870405118913126654025177278468849915⟩ := by decide +kernel
theorem chunk011_03 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 36 12 = some ⟨-536766003303849857613670840732694173,-6749375759194707475174748520373348⟩ := by decide +kernel
theorem chunk011_04 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 48 12 = some ⟨-4023906048968421405025253143045922,64575488503227643634885300882577⟩ := by decide +kernel
theorem chunk011_05 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 60 12 = some ⟨-9705537707691519496173682707797,794932716194431987440101479721⟩ := by decide +kernel
theorem chunk011_06 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 72 12 = some ⟨-8323540758806475453605084939,1190063270369241388349236418⟩ := by decide +kernel
theorem chunk011_07 : variableJetChunk 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 84 12 = some ⟨-2514387876491044168640122,508488957700079558338899⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk011_07
  have h06 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 72 12 12 chunk011_06 h07
  have h05 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 60 12 24 chunk011_05 h06
  have h04 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 48 12 36 chunk011_04 h05
  have h03 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 36 12 48 chunk011_03 h04
  have h02 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 24 12 60 chunk011_02 h03
  have h01 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 12 12 72 chunk011_01 h02
  have h00 := variableJetChunk_append 1 true (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 8 20 96 11 0 12 84 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
