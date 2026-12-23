import MathProofs.SequentialBernBendSegA2500B2600Lo0Hi2Values

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
theorem chunk042_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 0 12 = some ⟨-31589849267985186794695180681114828260,-6340968210854353696365537975485556964⟩ := by decide +kernel
theorem chunk042_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 12 12 = some ⟨-124115934790516831884989097495108980325,-41853535132466134665722632440466103951⟩ := by decide +kernel
theorem chunk042_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 24 12 = some ⟨-138790479572959935806264623449927197107,-61512977430641768658908228629378234433⟩ := by decide +kernel
theorem chunk042_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 36 12 = some ⟨-83458374246881286251515988282495531481,-45664222403890851329646104315713916620⟩ := by decide +kernel
theorem chunk042_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 48 12 = some ⟨-34189797214599560079687653120829561678,-18829634366003126884963265941389948902⟩ := by decide +kernel

theorem row042 : row 42 = some (R 42) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk042_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 36 12 12 chunk042_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 24 12 24 chunk042_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 12 12 36 chunk042_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 42 0 12 48 chunk042_00 h01
  exact h00
theorem chunk043_00 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 0 12 = some ⟨-33127112848473018179192369516007451919,-6807300070258967298317323284345525563⟩ := by decide +kernel
theorem chunk043_01 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 12 12 = some ⟨-129087662160919590463269360678108520613,-43500428714199108280324539200881210255⟩ := by decide +kernel
theorem chunk043_02 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 24 12 = some ⟨-142729525982576096798155760376501703800,-63351863463973524670602359253030352899⟩ := by decide +kernel
theorem chunk043_03 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 36 12 = some ⟨-85748787688450695462857698168674501705,-47366695460825888157770190466787953813⟩ := by decide +kernel
theorem chunk043_04 : bernJetChunk 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 48 12 = some ⟨-35201410534286338556459888100932731449,-19977033212669559583766713652799909461⟩ := by decide +kernel

theorem row043 : row 43 = some (R 43) := by
  unfold row
  rw [← bernJetRow_of_whole_chunk]
  have h04 := chunk043_04
  have h03 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 36 12 12 chunk043_03 h04
  have h02 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 24 12 24 chunk043_02 h03
  have h01 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 12 12 36 chunk043_01 h02
  have h00 := bernJetChunk_append 2 false (expLattice 256 lattice256Literal.eval) boxA ShortLiterals.B ShortLiterals.W 0 2 72 60 43 0 12 48 chunk043_00 h01
  exact h00

end MathProofs.SequentialRobustLearning.BernRiskShortA2500B2600
