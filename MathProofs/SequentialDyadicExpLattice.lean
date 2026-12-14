import MathProofs.SequentialDyadicExp

/-! Quantize once onto a uniform integer lattice. A checked lattice table
can replace expensive re-evaluation of exponentials at each interval endpoint. -/
namespace MathProofs.SequentialRobustLearning.DyadicBox
set_option maxHeartbeats 800000

def latticeLower (A : DyadicBox) (m : ℤ) : ℤ := A.lo*m/scale
def latticeUpper (A : DyadicBox) (m : ℤ) : ℤ := ceilQuot (A.hi*m) scale

theorem lattice_input_enclosure {A : DyadicBox} {m : ℤ} {x : ℝ} (hm : 0 < m) (hA : A.Holds x) :
    ((A.latticeLower m:ℤ):ℝ)/(m:ℝ) ≤ x ∧
      x ≤ ((A.latticeUpper m:ℤ):ℝ)/(m:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL := cast_floor_le (A.lo*m) scale scale_pos
  have hU := le_cast_ceil (A.hi*m) scale scale_pos
  rw [Int.cast_mul] at hL hU
  have hL' : ((A.latticeLower m:ℤ):ℝ) ≤ A.lower*(m:ℝ) := by
    calc
      _ ≤ ((A.lo:ℝ)*(m:ℝ))/(scale:ℝ) := hL
      _ = _ := by unfold lower; ring
  have hU' : A.upper*(m:ℝ) ≤ ((A.latticeUpper m:ℤ):ℝ) := by
    calc
      _ = ((A.hi:ℝ)*(m:ℝ))/(scale:ℝ) := by unfold upper; ring
      _ ≤ _ := hU
  exact ⟨(div_le_iff₀ hm').2 (hL'.trans (mul_le_mul_of_nonneg_right hA.1 hm'.le)),
    (le_div_iff₀ hm').2 ((mul_le_mul_of_nonneg_right hA.2 hm'.le).trans hU')⟩

def expLattice (m : ℤ) (table : ℤ → Option DyadicBox) (A : DyadicBox) : Option DyadicBox := do
  let l ← table (A.latticeLower m)
  let u ← table (A.latticeUpper m)
  pure ⟨l.lo,u.hi⟩

theorem expLattice_sound {m : ℤ} {table : ℤ → Option DyadicBox} {A R : DyadicBox} {x : ℝ}
    (hm : 0 < m) (hT : ∀ k D, table k = some D → D.Holds (Real.exp ((k:ℝ)/(m:ℝ))))
    (hA : A.Holds x) (hr : A.expLattice m table = some R) :
    R.Holds (Real.exp x) := by
  rcases lattice_input_enclosure hm hA with ⟨hl,hu⟩
  cases hL : table (A.latticeLower m) with
  | none => simp [expLattice,hL] at hr
  | some L =>
    cases hU : table (A.latticeUpper m) with
    | none => simp [expLattice,hL,hU] at hr
    | some U =>
      have hE : (⟨L.lo,U.hi⟩ : DyadicBox) = R := by simpa [expLattice,hL,hU] using hr
      rw [←hE]
      exact ⟨(hT _ _ hL).1.trans (Real.exp_le_exp.mpr hl),
        (Real.exp_le_exp.mpr hu).trans (hT _ _ hU).2⟩

#print axioms expLattice_sound
end MathProofs.SequentialRobustLearning.DyadicBox
