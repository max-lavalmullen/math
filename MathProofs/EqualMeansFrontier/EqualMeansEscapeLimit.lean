import MathProofs.EqualMeansFrontier.EqualMeansSharpEscapeUpper
import MathProofs.EqualMeansFrontier.EqualMeansEscapeWitness
namespace OrderValue
open Filter Topology
noncomputable section

theorem equal_sharp_escape_mass_closed :
    equalSharpEscapeMass=(19-2*Real.sqrt 34)/10 := by
  rw [equal_sharp_escape_mass_formula]
  have C : 2+equalFrontierC ≠ 0 := by linarith [equalFrontier_c_range.1]
  field_simp [C]
  have H := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  unfold equalFrontierC
  linear_combination (2:ℝ)*H

/-- All near-sharp, unit-mean finite-law sequences with sorted one-stop
values have the same escaped mean above every fixed cutoff at least two,
conditional on the existing global certificate. -/
theorem equal_sharp_escape_tendsto (cover : EqualMeanClassifies)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (ε : ℕ → ℝ) (eps0 : ∀ i, 0≤ε i) (epslim : Tendsto ε atTop (𝓝 0))
    (hε : ∀ i, equalUnitGap (X i) (Y i) (Z i)≤ε i)
    {R : ℝ} (R2 : 2≤R) :
    Tendsto (fun i => tailMeanAbove (Z i) R) atTop (𝓝 equalSharpEscapeMass) := by
  have sm : Tendsto (fun i => Real.sqrt (ε i/3)) atTop (𝓝 0) := by
    have H := (epslim.div_const (3:ℝ)).sqrt
    simpa using H
  have epssmall : ∀ᶠ i in atTop, ε i<equalFrontierOutsideMargin :=
    (tendsto_order.1 epslim).2 _ equalFrontierOutsideMargin_pos
  have const : Tendsto (fun _ : ℕ => equalSharpEscapeMass) atTop (𝓝 equalSharpEscapeMass) := tendsto_const_nhds
  have lower : Tendsto (fun i => equalSharpEscapeMass-4*ε i-3*Real.sqrt (ε i/3)-R*ε i/2)
      atTop (𝓝 equalSharpEscapeMass) := by
    have H := (((const.sub (epslim.const_mul (4:ℝ))).sub (sm.const_mul (3:ℝ))).sub
      ((epslim.const_mul R).div_const 2))
    simpa using H
  have upper : Tendsto (fun i => equalSharpEscapeMass+6*ε i+3*Real.sqrt (ε i/3))
      atTop (𝓝 equalSharpEscapeMass) := by
    have H := ((const.add (epslim.const_mul (6:ℝ))).add (sm.const_mul (3:ℝ)))
    simpa using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [epssmall] with i hi
    exact equal_near_optimal_sharp_escape cover (X i) (Y i) (Z i) (mx i) (my i) (mz i)
      (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
      (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
      (by linarith : 0≤R) (eps0 i) (hε i) hi
  · filter_upwards [epssmall] with i hi
    exact equal_near_optimal_sharp_escape_upper cover (X i) (Y i) (Z i) (mx i) (my i) (mz i)
      (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
      (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
      R2 (eps0 i) (hε i) hi

/-- Meanwhile the probability above the upper shoulder must vanish. -/
theorem equal_sharp_tail_probability_tendsto (cover : EqualMeanClassifies)
    {n m t : ℕ → ℕ} (X : (i : ℕ) → Law (n i)) (Y : (i : ℕ) → Law (m i)) (Z : (i : ℕ) → Law (t i))
    (mx : ∀ i, mu (X i)=1) (my : ∀ i, mu (Y i)=1) (mz : ∀ i, mu (Z i)=1)
    (xy : ∀ i, stop (X i) 1≤stop (Y i) 1) (yz : ∀ i, stop (Y i) 1≤stop (Z i) 1)
    (ε : ℕ → ℝ) (eps0 : ∀ i, 0≤ε i) (epslim : Tendsto ε atTop (𝓝 0))
    (hε : ∀ i, equalUnitGap (X i) (Y i) (Z i)≤ε i) :
    Tendsto (fun i => tailProbability (Z i) (stop (Y i) 1)) atTop (𝓝 0) := by
  have epssmall : ∀ᶠ i in atTop, ε i<equalFrontierOutsideMargin :=
    (tendsto_order.1 epslim).2 _ equalFrontierOutsideMargin_pos
  have upper : Tendsto (fun i => ε i/2) atTop (𝓝 0) := by simpa using epslim.div_const (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun i => tailProbability_nonneg (Z i) _
  · filter_upwards [epssmall] with i hi
    have H := equal_near_optimal_escape cover (X i) (Y i) (Z i) (mx i) (my i) (mz i)
      (a:=stop (X i) 1-1) (b:=stop (Y i) 1-1) (c:=stop (Z i) 1-1)
      (by ring) (by ring) (by ring) (sub_le_sub_right (xy i) 1) (sub_le_sub_right (yz i) 1)
      (R:=2) (by norm_num) (hε i) hi
    simpa only [show ∀ x : ℝ, 1+(x-1)=x by intro x; ring] using H.2.2.2.1

#print axioms equal_sharp_escape_mass_closed
#print axioms equal_sharp_escape_tendsto
#print axioms equal_sharp_tail_probability_tendsto
end
end OrderValue
