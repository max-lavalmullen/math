import MathProofs.WassersteinJacobianDensity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The common-base interpolant inherits global injectivity and the
exact density identity once the endpoint chart derivatives have positive
quadratic forms. The chart pieces need not be open or disjoint. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsAddHaarMeasure m]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem strict_monotone_mix_injOn {U V : E → E} {S : Set E}
    (hU : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < ⟪x-y,U x-U y⟫_ℝ)
    (hV : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < ⟪x-y,V x-V y⟫_ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    InjOn (fun x ↦ (1-t) • U x+t • V x) S := by
  intro x hx y hy eq
  by_contra ne
  have A := hU x hx y hy ne
  have B := hV x hx y hy ne
  have E : (1-t) • (U x-U y)+t • (V x-V y) = 0 := by
    calc
      _ = (1-t) • U x+t • V x - ((1-t) • U y+t • V y) := by
        simp only [smul_sub]; abel
      _ = 0 := sub_eq_zero.mpr eq
  have Z := congrArg (fun z ↦ ⟪x-y,z⟫_ℝ) E
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at Z
  rcases eq_or_lt_of_le ht.1 with rfl | h
  · linarith
  · have p := mul_pos h B
    have q := mul_nonneg (sub_nonneg.mpr ht.2) A.le
    linarith

theorem mix_chart_density {μ : Measure E} [IsFiniteMeasure μ]
    (ac : μ ≪ m) {U V : E → E} (mU : Measurable U) (mV : Measurable V)
    {A B : E → E →L[ℝ] E} (S T : ℕ → Set E)
    (mS : ∀ i, MeasurableSet (S i)) (mT : ∀ i, MeasurableSet (T i))
    (aS : ∀ᵐ x ∂μ, x ∈ ⋃ i, S i) (aT : ∀ᵐ x ∂μ, x ∈ ⋃ i, T i)
    (dU : ∀ i, ∀ x ∈ S i, HasFDerivWithinAt U (A x) (S i) x)
    (dV : ∀ i, ∀ x ∈ T i, HasFDerivWithinAt V (B x) (T i) x)
    (sU : ∀ x ∈ ⋃ i, S i, ∀ y ∈ ⋃ i, S i, x ≠ y → 0 < ⟪x-y,U x-U y⟫_ℝ)
    (sV : ∀ x ∈ ⋃ i, T i, ∀ y ∈ ⋃ i, T i, x ≠ y → 0 < ⟪x-y,V x-V y⟫_ℝ)
    (pos : ∀ᵐ x ∂μ, ∀ w ≠ 0, 0 < ⟪w,A x w⟫_ℝ ∧ 0 < ⟪w,B x w⟫_ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let W := fun x ↦ (1-t) • U x+t • V x
    let μt := μ.map W
    μt ≪ m ∧ ∀ᵐ x ∂μ, μt.rnDeriv m (W x) *
      ENNReal.ofReal |((1-t) • A x+t • B x).det| = μ.rnDeriv m x := by
  let P (i : ℕ × ℕ) := S i.1 ∩ T i.2
  have aP : ∀ᵐ x ∂μ, x ∈ ⋃ i, P i := by
    filter_upwards [aS,aT] with x xS xT
    obtain ⟨i,hi⟩ := mem_iUnion.mp xS
    obtain ⟨j,hj⟩ := mem_iUnion.mp xT
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  have pS : (⋃ i, P i) ⊆ ⋃ i, S i := by
    intro x hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨_,hi.1⟩
  have pT : (⋃ i, P i) ⊆ ⋃ i, T i := by
    intro x hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨_,hi.2⟩
  have det : ∀ᵐ x ∂μ, ((1-t) • A x+t • B x).det ≠ 0 := by
    filter_upwards [pos] with x px
    let D := (1-t) • A x+t • B x
    change D.det ≠ 0
    intro z
    have L := LinearMap.bot_lt_ker_of_det_eq_zero (f:=(D : E →ₗ[ℝ] E)) z
    obtain ⟨w,hw,h0⟩ := SetLike.exists_of_lt L
    have w0 : w ≠ 0 := fun h ↦ h0 (by simp [h])
    have hz : D w = 0 := LinearMap.mem_ker.mp hw
    have Z := congrArg (fun y ↦ ⟪w,y⟫_ℝ) hz
    simp only [D,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_right,
      real_inner_smul_right,inner_zero_right] at Z
    obtain ⟨a,b⟩ := px w w0
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at Z
      linarith
    · linarith [mul_pos h b,mul_nonneg (sub_nonneg.mpr ht.2) a.le]
  exact jacobian_countable_chart_density P (fun i ↦ (mS i.1).inter (mT i.2)) aP
    (strict_monotone_mix_injOn
      (fun x hx y hy h ↦ sU x (pS hx) y (pS hy) h)
      (fun x hx y hy h ↦ sV x (pT hx) y (pT hy) h) ht)
    ((mU.const_smul (1-t)).add (mV.const_smul t)) ac
    (fun i x hx ↦ (((dU i.1 x hx.1).mono inter_subset_left).const_smul (1-t)).add
      (((dV i.2 x hx.2).mono inter_subset_right).const_smul t)) det

#print axioms strict_monotone_mix_injOn
#print axioms mix_chart_density
end
end WassersteinHarmonicMapUniqueness
