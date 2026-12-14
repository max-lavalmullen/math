import MathProofs.SequentialBendSegA1800B1900Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1800B1900
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk026_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 0 12 = some ⟨-265630697839933467983255355556262781870,4210281022597701268327335322881696071⟩ := by decide +kernel
theorem chunk026_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 12 12 = some ⟨-485563837213112843107485926388478818105,-125227430506315639597484304866928858223⟩ := by decide +kernel
theorem chunk026_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 24 12 = some ⟨-156535453586077116936952882355583106899,-52614141022895682781172278998178634730⟩ := by decide +kernel
theorem chunk026_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 36 12 = some ⟨-15926570609262225630840169625998411120,-1077384740123022557896083516675281323⟩ := by decide +kernel
theorem chunk026_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 48 12 = some ⟨-203660588659678215604317073430874989,1011091939850919885395581760981368965⟩ := by decide +kernel
theorem chunk026_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 60 12 = some ⟨12248304249035892554818869437758104,107979054303997576138882849167487837⟩ := by decide +kernel

theorem row026 : row 26 = some (R 26) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk026_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 48 12 12 chunk026_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 36 12 24 chunk026_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 24 12 36 chunk026_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 12 12 48 chunk026_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 26 0 12 60 chunk026_00 h01
  exact h00
theorem chunk027_00 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 0 12 = some ⟨-289840749159237742350782992330031157194,11275477353351632855306805160503453829⟩ := by decide +kernel
theorem chunk027_01 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 12 12 = some ⟨-516559879437685303419472402922435467454,-128690551943381416440372801316144148149⟩ := by decide +kernel
theorem chunk027_02 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 24 12 = some ⟨-167956356259289396959090878504327607721,-59686120323603515929854257150190574020⟩ := by decide +kernel
theorem chunk027_03 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 36 12 = some ⟨-17083201671835993562813530101656390900,-2117159412677219106464492218277671578⟩ := by decide +kernel
theorem chunk027_04 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 48 12 = some ⟨-186137673357197829380091731019917599,895174550084013914524988197971126060⟩ := by decide +kernel
theorem chunk027_05 : segmentJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 60 12 = some ⟨11933553211225721202544413980572858,100334545036952647167038048414160076⟩ := by decide +kernel

theorem row027 : row 27 = some (R 27) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h05 := chunk027_05
  have h04 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 48 12 12 chunk027_04 h05
  have h03 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 36 12 24 chunk027_03 h04
  have h02 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 24 12 36 chunk027_02 h03
  have h01 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 12 12 48 chunk027_01 h02
  have h00 := segmentJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 72 27 0 12 60 chunk027_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA1800B1900
