import MathProofs.SequentialRiskSegA3400B3675Lo0Hi4Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA3400B3675
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk001_00 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 0 12 = some ⟨20945434066919118751970462155882,18886746989685411969211351842992165⟩ := by decide +kernel
theorem chunk001_01 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 12 12 = some ⟨610471840695045650999841124413273,96382382346196146114219432599313408⟩ := by decide +kernel
theorem chunk001_02 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 24 12 = some ⟨1961043623518919507520459304845109,200721907735374051495980241128489478⟩ := by decide +kernel
theorem chunk001_03 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 36 12 = some ⟨3045027887389884327061151232219186,274873019360645047176903408447355594⟩ := by decide +kernel
theorem chunk001_04 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 48 12 = some ⟨3437739134369255764938619599531163,292128355382491554679497338335853397⟩ := by decide +kernel
theorem chunk001_05 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 60 12 = some ⟨3053322752045361290443476665684098,252221760568892224095963832205287281⟩ := by decide +kernel
theorem chunk001_06 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 72 12 = some ⟨2254148119210497939714851754783935,181796808696353560385256234311007722⟩ := by decide +kernel
theorem chunk001_07 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 84 12 = some ⟨1380690013542301385315195111718349,112860367025600535217350715747620229⟩ := by decide +kernel
theorem chunk001_08 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 96 12 = some ⟨736489834238866636972088966260894,60494919964090100769193664876185482⟩ := by decide +kernel
theorem chunk001_09 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 108 12 = some ⟨342001353648037872511347584272553,28236928565691363158774893442913017⟩ := by decide +kernel
theorem chunk001_10 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 120 12 = some ⟨138082404558926975029002846506577,11504494175173724572893205299228996⟩ := by decide +kernel
theorem chunk001_11 : segmentJetChunk 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 132 12 = some ⟨50029481469697890142183563719575,4129156885477279883060214448193030⟩ := by decide +kernel

theorem row001 : row 1 = some (R 1) := by
  unfold row
  rw [← segmentJetRow_of_whole_chunk]
  have h11 := chunk001_11
  have h10 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 120 12 12 chunk001_10 h11
  have h09 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 108 12 24 chunk001_09 h10
  have h08 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 96 12 36 chunk001_08 h09
  have h07 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 84 12 48 chunk001_07 h08
  have h06 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 72 12 60 chunk001_06 h07
  have h05 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 60 12 72 chunk001_05 h06
  have h04 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 48 12 84 chunk001_04 h05
  have h03 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 36 12 96 chunk001_03 h04
  have h02 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 24 12 108 chunk001_02 h03
  have h01 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 12 12 120 chunk001_01 h02
  have h00 := segmentJetChunk_append 0 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 4 72 144 1 0 12 132 chunk001_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA3400B3675
