import MathProofs.SequentialBernBendSegA2200B2300Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk014_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 0 12 = some ⟨-24239517082763425681596244422321062431,4973162763575506273836984264998859544⟩ := by decide +kernel
theorem chunk014_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 12 12 = some ⟨-78018492118104127195886072278849451472,-2063005078887447039666587498872323011⟩ := by decide +kernel
theorem chunk014_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 24 12 = some ⟨-59758232209723300066931507454798725747,-6610918074870884665898895722887817681⟩ := by decide +kernel
theorem chunk014_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 36 12 = some ⟨-16331911335806586996074818258309448731,-835141901721179785627120999628926867⟩ := by decide +kernel
theorem chunk014_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 48 12 = some ⟨-978371010548777749914067169290848167,2114025813431655584058694045858398089⟩ := by decide +kernel
theorem chunk014_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 60 12 = some ⟨141385804244620198687563668362604636,977486549096784277909078385908246173⟩ := by decide +kernel
theorem chunk014_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 72 12 = some ⟨36153696329339045422321755086302035,192609384209004620294049942908676251⟩ := by decide +kernel

theorem row014 : row 14 = some (R 14) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk014_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 60 12 12 chunk014_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 48 12 24 chunk014_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 36 12 36 chunk014_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 24 12 48 chunk014_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 12 12 60 chunk014_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 14 0 12 72 chunk014_00 h01
  exact h00
theorem chunk015_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 0 12 = some ⟨-33232302848458893890427483486877796872,2778079681273402889690129256362064794⟩ := by decide +kernel
theorem chunk015_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 12 12 = some ⟨-101915099710516634141454850174514278145,-10491462978072744790330504548975014012⟩ := by decide +kernel
theorem chunk015_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 24 12 = some ⟨-71779769590085839492293720307900458239,-12661573944202984947827823081369537132⟩ := by decide +kernel
theorem chunk015_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 36 12 = some ⟨-18591700391823295780009124386917594958,-2161327519174459093098987833776149983⟩ := by decide +kernel
theorem chunk015_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 48 12 = some ⟨-1039994470476948185255889254533386095,1993134807036758233022326997691927371⟩ := by decide +kernel
theorem chunk015_05 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 60 12 = some ⟨154374536308267548874811867961858455,991493504169930773045017517718499044⟩ := by decide +kernel
theorem chunk015_06 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 72 12 = some ⟨36882345505239516225709643615916073,191636005729356513404757865877759947⟩ := by decide +kernel

theorem row015 : row 15 = some (R 15) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h06 := chunk015_06
  have h05 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 60 12 12 chunk015_05 h06
  have h04 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 48 12 24 chunk015_04 h05
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 36 12 36 chunk015_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 24 12 48 chunk015_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 12 12 60 chunk015_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 32 84 15 0 12 72 chunk015_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2200B2300
