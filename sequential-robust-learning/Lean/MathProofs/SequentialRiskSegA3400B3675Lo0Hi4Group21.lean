import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 0 12 = some ⟨5890024713323895307898440720361001645,18135163223509715445769661886104675998⟩ := by decide +kernel
theorem chunk042_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 12 12 = some ⟨36445015827055977109205019445558580574,75509263122765913454411939216355058366⟩ := by decide +kernel
theorem chunk042_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 24 12 = some ⟨66315282588613853076180411610090945627,112021074631997626771309945259771275559⟩ := by decide +kernel
theorem chunk042_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 36 12 = some ⟨74614688650076778629530330694307460884,112625286372547622394407230517314427710⟩ := by decide +kernel
theorem chunk042_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 48 12 = some ⟨63004992589720104848935043452713407077,88899602588500329252455123534088739084⟩ := by decide +kernel
theorem chunk042_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 60 12 = some ⟨42512434115939944230492445951222000515,57215215869641531070555470327218618547⟩ := by decide +kernel
theorem chunk042_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 72 12 = some ⟨23248298482607136146621478011819717269,31070970007848390628608508392726233043⟩ := by decide +kernel
theorem chunk042_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 84 12 = some ⟨10081613622878649513746853733372543335,15015770725718368085571196248151739170⟩ := by decide +kernel
theorem chunk042_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 96 12 = some ⟨3722979552243291205671767475613580452,6207299184839223938148386827412538018⟩ := by decide +kernel
theorem chunk042_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 108 12 = some ⟨1190056665554129262911820092354419453,2213413516507716290206987261267319560⟩ := by decide +kernel
theorem chunk042_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 120 12 = some ⟨332247480187909061041944743708319018,688737744328509667167658484299737599⟩ := by decide +kernel
theorem chunk042_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 132 12 = some ⟨81689527608036105683011001717403035,188427010283991655845968450428595445⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk042_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 120 12 12 chunk042_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 108 12 24 chunk042_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 96 12 36 chunk042_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 84 12 48 chunk042_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 72 12 60 chunk042_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 60 12 72 chunk042_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 48 12 84 chunk042_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 36 12 96 chunk042_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 24 12 108 chunk042_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 12 12 120 chunk042_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 42 0 12 132 chunk042_00 h01
  exact h00
theorem chunk043_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 0 12 = some ⟨5731430879517212862072254812868398469,17688072492979382256291057119462279897⟩ := by decide +kernel
theorem chunk043_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 12 12 = some ⟨35377713619414894826831534053061876189,73737435569681663175467391465770689997⟩ := by decide +kernel
theorem chunk043_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 24 12 = some ⟨64441217071161691108395315040615879828,109569135093805478581691982386665487272⟩ := by decide +kernel
theorem chunk043_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 36 12 = some ⟨72775826793155975473943345058640789648,110695326260535519385825078839308403314⟩ := by decide +kernel
theorem chunk043_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 48 12 = some ⟨61584845112682748635482110091311902663,87738130798692677353753545354770253396⟩ := by decide +kernel
theorem chunk043_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 60 12 = some ⟨41694300383367770007068413468888365204,56544919761288172467660140296875156208⟩ := by decide +kernel
theorem chunk043_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 72 12 = some ⟨22922402107948222343097810428228818694,30436132661015009672719786565043625089⟩ := by decide +kernel
theorem chunk043_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 84 12 = some ⟨9956824674370370362978582165820427927,14597104532042171605350734879999699382⟩ := by decide +kernel
theorem chunk043_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 96 12 = some ⟨3653313602543012992576350485510494937,6009902749749197313429656041431906756⟩ := by decide +kernel
theorem chunk043_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 108 12 = some ⟨1160224187004643410606748599770508717,2131864843190698548799926341520165387⟩ := by decide +kernel
theorem chunk043_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 120 12 = some ⟨322411104276187866801240620332340335,660389831845147177767999140115262462⟩ := by decide +kernel
theorem chunk043_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 132 12 = some ⟨78852130014505219736383717396244387,179742102782094750720390652266523553⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk043_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 120 12 12 chunk043_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 108 12 24 chunk043_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 96 12 36 chunk043_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 84 12 48 chunk043_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 72 12 60 chunk043_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 60 12 72 chunk043_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 48 12 84 chunk043_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 36 12 96 chunk043_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 24 12 108 chunk043_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 12 12 120 chunk043_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 43 0 12 132 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
