import MathProofs.SequentialRiskShortA4225B4650Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk030_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 0 12 = some ⟨2857660923578812503987303496306110982,16717807874482097740057404649977856311⟩ := by decide +kernel
theorem chunk030_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 12 12 = some ⟨7503564782852378386888885703762519174,32655484860033825322545677846836577480⟩ := by decide +kernel
theorem chunk030_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 24 12 = some ⟨2051373109657837252269504942573333469,7295624931236408571763211662551102930⟩ := by decide +kernel
theorem chunk030_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 36 12 = some ⟨97543739405143294702172462302950549,302734784218994636787767632081495017⟩ := by decide +kernel
theorem chunk030_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 48 12 = some ⟨833332539799985528707189067828639,5022691256042279720943561461012095⟩ := by decide +kernel
theorem chunk030_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 60 12 = some ⟨2117609414803580083746804083389,25177329020152461378583261817266⟩ := by decide +kernel
theorem chunk030_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 72 12 = some ⟨1618214872091070291187996620,38754433847710982742857601054⟩ := by decide +kernel
theorem chunk030_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 84 12 = some ⟨392052624004637635926031,18368477771683515344736557⟩ := by decide +kernel
theorem chunk030_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 96 12 = some ⟨27780052064491827276,2646367383029977235304⟩ := by decide +kernel
theorem chunk030_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 108 12 = some ⟨599461670896978,114804997032205855⟩ := by decide +kernel

theorem row030 : row 30 = some (R 30) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk030_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 96 12 12 chunk030_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 84 12 24 chunk030_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 72 12 36 chunk030_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 60 12 48 chunk030_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 48 12 60 chunk030_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 36 12 72 chunk030_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 24 12 84 chunk030_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 12 12 96 chunk030_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 30 0 12 108 chunk030_00 h01
  exact h00
theorem chunk031_00 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 0 12 = some ⟨2172450184544702366163948468026996956,13635994503461891109892385906163070756⟩ := by decide +kernel
theorem chunk031_01 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 12 12 = some ⟨6059559335861509452574893916114164536,28549735615764850419885436719991259739⟩ := by decide +kernel
theorem chunk031_02 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 24 12 = some ⟨1690237311304097697578972078084913144,6497596418475336535669161737018505710⟩ := by decide +kernel
theorem chunk031_03 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 36 12 = some ⟨83758186132969186638903336269817786,257602272998399316823672752111019402⟩ := by decide +kernel
theorem chunk031_04 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 48 12 = some ⟨721295640492089349905862380379694,4197990352538135685787424377758765⟩ := by decide +kernel
theorem chunk031_05 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 60 12 = some ⟨1815312173084935194548871104700,20939884885276375593548583114039⟩ := by decide +kernel
theorem chunk031_06 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 72 12 = some ⟨1408861085266719351127741900,33153332451739267667124492910⟩ := by decide +kernel
theorem chunk031_07 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 84 12 = some ⟨332307439479965421041513,15662970829351426004025266⟩ := by decide +kernel
theorem chunk031_08 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 96 12 = some ⟨23450817256931108590,2235943263497152825051⟩ := by decide +kernel
theorem chunk031_09 : variableJetChunk 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 108 12 = some ⟨512630129762269,98961873238202309⟩ := by decide +kernel

theorem row031 : row 31 = some (R 31) := by
  unfold row
  rw [← variableJetRow_of_whole_chunk]
  have h09 := chunk031_09
  have h08 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 96 12 12 chunk031_08 h09
  have h07 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 84 12 24 chunk031_07 h08
  have h06 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 72 12 36 chunk031_06 h07
  have h05 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 60 12 48 chunk031_05 h06
  have h04 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 48 12 60 chunk031_04 h05
  have h03 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 36 12 72 chunk031_03 h04
  have h02 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 24 12 84 chunk031_02 h03
  have h01 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 12 12 96 chunk031_01 h02
  have h00 := variableJetChunk_append 0 false (expLattice 64 lattice64Literal.eval) boxA ShortLiterals.B ShortLiterals.W 11 40 120 31 0 12 108 chunk031_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
