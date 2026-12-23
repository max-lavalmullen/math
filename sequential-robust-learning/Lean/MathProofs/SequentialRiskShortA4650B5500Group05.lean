import MathProofs.SequentialRiskShortA4650B5500Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk010_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 0 12 = some ⟨30159373105282277478451831380232021891,104962019815617016512886023463975377793⟩ := by decide +kernel
theorem chunk010_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 12 12 = some ⟨25304737737892283507037546472130773650,54632586524591886175681202272671771596⟩ := by decide +kernel
theorem chunk010_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 24 12 = some ⟨701335081389630917890417079094442909,3861286464532145301612201488453575415⟩ := by decide +kernel
theorem chunk010_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 36 12 = some ⟨1770959490900592326874547782220156,28004646337395422372447045075975028⟩ := by decide +kernel
theorem chunk010_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 48 12 = some ⟨447903538711735568268388629581,20436415171805434201991951412284⟩ := by decide +kernel
theorem chunk010_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 60 12 = some ⟨12169873158594560528866402,1579948847169444756928860632⟩ := by decide +kernel
theorem chunk010_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 72 12 = some ⟨34931732914799724937,13070572973181820828319⟩ := by decide +kernel
theorem chunk010_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 84 12 = some ⟨10921706108973,11460796775131913⟩ := by decide +kernel

theorem row010 : row 10 = some (R 10) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk010_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 72 12 12 chunk010_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 60 12 24 chunk010_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 48 12 36 chunk010_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 36 12 48 chunk010_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 24 12 60 chunk010_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 12 12 72 chunk010_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 10 0 12 84 chunk010_00 h01
  exact h00
theorem chunk011_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 0 12 = some ⟨28331226179547391689378896000041840630,104733705531308421422668116034392397221⟩ := by decide +kernel
theorem chunk011_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 12 12 = some ⟨25201277192036047685430767212618475276,53705352217319863526977634202216076653⟩ := by decide +kernel
theorem chunk011_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 24 12 = some ⟨731839859755323675822246665756850737,3929898546648768820749104529986777754⟩ := by decide +kernel
theorem chunk011_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 36 12 = some ⟨1817891095905947047305593606873477,29637452409542486100265547126305920⟩ := by decide +kernel
theorem chunk011_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 48 12 = some ⟨462100138065852247602460104206,22501128517484816864583635708071⟩ := by decide +kernel
theorem chunk011_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 60 12 = some ⟨12608557789614060269110506,1810861375976163711007278939⟩ := by decide +kernel
theorem chunk011_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 72 12 = some ⟨36598210832089374028,15585922251612257820830⟩ := by decide +kernel
theorem chunk011_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 84 12 = some ⟨11340952306044,14427611788460450⟩ := by decide +kernel

theorem row011 : row 11 = some (R 11) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h07 := chunk011_07
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 72 12 12 chunk011_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 60 12 24 chunk011_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 48 12 36 chunk011_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 36 12 48 chunk011_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 24 12 60 chunk011_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 12 12 72 chunk011_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 12 32 96 11 0 12 84 chunk011_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
