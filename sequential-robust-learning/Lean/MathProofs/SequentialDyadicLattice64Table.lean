import MathProofs.SequentialDyadicLattice64
import MathProofs.SequentialDyadicCoarseTotal

/-! Analytic validation for the 64 fractional entries and two bases. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 800000

def lattice64Table : ExpLattice64 where
  positiveUnit := (integer 1).expTotal
  negativeUnit := (integer (-1)).expTotal
  residue := cacheFin fun r ↦ (ratio (r:ℕ) 64).expTotal

theorem lattice64Table_valid : lattice64Table.Valid := by
  have h₁ : (integer 1).Holds (1:ℝ) := by simpa using holds_integer 1
  have hn : (integer (-1)).Holds (-1:ℝ) := by simpa using holds_integer (-1)
  refine ⟨holds_expTotal h₁ (by norm_num),holds_expTotal hn (by norm_num),?_⟩
  intro r
  have Hr : (ratio (r:ℕ) 64).Holds (((r:ℕ):ℝ)/64) := by
    simpa using holds_ratio ((r:ℕ):ℤ) 64 (by norm_num)
  have hR : ((r:ℕ):ℝ) ≤ 64 := by exact_mod_cast r.isLt.le
  have hz : |((r:ℕ):ℝ)/64| ≤ 256 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hR]
  simpa [lattice64Table] using holds_expTotal Hr hz

#print axioms lattice64Table_valid
end MathProofs.SequentialRobustLearning
