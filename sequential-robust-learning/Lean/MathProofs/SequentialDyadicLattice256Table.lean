import MathProofs.SequentialDyadicLattice256
import MathProofs.SequentialDyadicCoarseTotal

/-! Analytic validation for the 256 fractional entries and two bases. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000

def lattice256Table : ExpLattice256 where
  positiveUnit := (integer 1).expTotal
  negativeUnit := (integer (-1)).expTotal
  residue r := (ratio (r:ℕ) 256).expTotal

theorem lattice256Table_valid : lattice256Table.Valid := by
  have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have hn : (integer (-1)).Holds (-1:ℝ) := by simpa using holds_integer (-1)
  refine ⟨holds_expTotal h₁ (by norm_num),holds_expTotal hn (by norm_num),?_⟩
  intro r
  have Hr : (ratio (r:ℕ) 256).Holds (((r:ℕ):ℝ)/256) := by
    simpa using holds_ratio ((r:ℕ):ℤ) 256 (by norm_num)
  have hR : ((r:ℕ):ℝ) ≤ 256 := by exact_mod_cast r.isLt.le
  have hz : |((r:ℕ):ℝ)/256| ≤ 256 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hR]
  simpa [lattice256Table] using holds_expTotal Hr hz

#print axioms lattice256Table_valid
end MathProofs.SequentialRobustLearning
