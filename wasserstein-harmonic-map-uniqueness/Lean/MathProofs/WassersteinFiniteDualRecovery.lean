import MathProofs.WassersteinKineticMinimum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A bound for the quadratic dual action on finite joint test
combinations produces an actual admissible Hilbert-space field. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
section Abstract
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def dualCombo (G : J → H) := Finsupp.linearCombination ℝ G
def dualRhs (b : J → ℝ) := Finsupp.linearCombination ℝ b

omit [CompleteSpace H] in
theorem quadratic_dual_yields_absolute {E : ℝ} (e0 : 0 ≤ E) (G : J → H) (b : J → ℝ)
    (bd : ∀ c, dualRhs b c - ‖dualCombo G c‖^2/2 ≤ E) :
    ∀ c, |dualRhs b c| ≤ Real.sqrt (2*E)*‖dualCombo G c‖ := by
  intro c
  let x := dualRhs b c
  let y := ‖dualCombo G c‖
  have nn (t : ℝ) : (0:ℝ) ≤ (y^2/2)*(t*t)+(-x)*t+E := by
    have h := bd (t • c)
    rw [map_smul,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    dsimp [x,y]
    nlinarith
  have D := discrim_le_zero nn
  unfold discrim at D
  have S : x^2 ≤ (Real.sqrt (2*E)*y)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  change |x| ≤ Real.sqrt (2*E)*y
  by_contra! h
  have T := pow_lt_pow_left₀ h (by positivity : 0 ≤ Real.sqrt (2*E)*y) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at T
  exact (not_lt_of_ge S) T

theorem finite_dual_recovers_field {E : ℝ} (e0 : 0 ≤ E) (G : J → H) (b : J → ℝ)
    (bd : ∀ c, dualRhs b c - ‖dualCombo G c‖^2/2 ≤ E) :
    ∃ v : H, (∀ j, ⟪G j,v⟫_ℝ = b j) ∧ ‖v‖^2/2 ≤ E := by
  let T := dualCombo G
  let C := dualRhs b
  let s := Real.sqrt (2*E)
  have B : ∀ c, ‖C c‖ ≤ s*‖T c‖ := quadratic_dual_yields_absolute e0 G b bd
  have ker : LinearMap.ker T ≤ LinearMap.ker C := by
    intro c hc
    have h := B c
    rw [LinearMap.mem_ker.mp hc,norm_zero,mul_zero] at h
    exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp h)
  let L : LinearMap.range T →ₗ[ℝ] ℝ := ((LinearMap.ker T).liftQ C ker).comp T.quotKerEquivRange.symm.toLinearMap
  have eval (c) : L (T.rangeRestrict c) = C c := by
    change (LinearMap.ker T).liftQ C ker (T.quotKerEquivRange.symm ⟨T c,⟨c,rfl⟩⟩) = _
    rw [T.quotKerEquivRange_symm_apply_image]
    rfl
  have hL (y : LinearMap.range T) : ‖L y‖ ≤ s*‖y‖ := by
    obtain ⟨c,hc⟩ := y.property
    have eq : T.rangeRestrict c = y := Subtype.ext hc
    rw [← eq,eval]
    exact B c
  let F := L.mkContinuous s hL
  obtain ⟨f,fext,fnorm⟩ := Real.exists_extension_norm_eq (LinearMap.range T) F
  let v := (InnerProductSpace.toDual ℝ H).symm f
  have normv : ‖v‖ ≤ s := by
    rw [show ‖v‖ = ‖f‖ from (InnerProductSpace.toDual ℝ H).symm.norm_map f,fnorm]
    exact L.mkContinuous_norm_le (Real.sqrt_nonneg _) hL
  have fval (c) : f (T c) = C c := (fext (T.rangeRestrict c)).trans (eval c)
  refine ⟨v,?_,?_⟩
  · intro j
    have h := fval (Finsupp.single j 1)
    simp only [T,C,dualCombo,dualRhs,Finsupp.linearCombination_single,one_smul] at h
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply).trans h
  · have H := pow_le_pow_left₀ (norm_nonneg _) normv 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*E)] at H
    linarith

end Abstract
variable {d q : ℕ} {Ω : Set (Coord d)} {μ : Kernel (Coord d) (Coord q)}

def weakRieszTest {Ω : Set (Coord d)} (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (t : WeakTest Ω q) : HilbertField ρ :=
  (InnerProductSpace.toDual ℝ _).symm (weakFieldOperator ρ t)

theorem weakRieszTest_eval {Ω : Set (Coord d)} (ρ : Measure (Phase d q))
    [IsFiniteMeasure ρ] (t : WeakTest Ω q) (v : HilbertField ρ) :
    ⟪weakRieszTest ρ t,v⟫_ℝ = weakFieldOperator ρ t v :=
  InnerProductSpace.toDual_symm_apply

theorem finite_weak_dual_recovers_all_equations (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (E : ℝ) (e0 : 0 ≤ E)
    (bd : ∀ c : WeakTest Ω q →₀ ℝ,
      dualRhs (weakFieldRhs ρ) c - ‖dualCombo (weakRieszTest ρ) c‖^2/2 ≤ E) :
    ∃ v : HilbertField ρ, v ∈ affineTests (weakFieldOperator (Ω:=Ω) ρ) (weakFieldRhs ρ) ∧ ‖v‖^2/2 ≤ E := by
  obtain ⟨v,hv,hE⟩ := finite_dual_recovers_field e0 (weakRieszTest ρ) (weakFieldRhs ρ) bd
  exact ⟨v,fun t ↦ (weakRieszTest_eval ρ t v).symm.trans (hv t),hE⟩

theorem dirichletEnergy_le_finite_weak_dual [IsFiniteMeasure (phaseMeasure Ω μ)]
    (E : ℝ) (e0 : 0 ≤ E)
    (bd : ∀ c : WeakTest Ω q →₀ ℝ,
      dualRhs (weakFieldRhs (phaseMeasure Ω μ)) c -
        ‖dualCombo (weakRieszTest (phaseMeasure Ω μ)) c‖^2/2 ≤ E) :
    dirichletEnergy Ω μ ≤ ENNReal.ofReal E := by
  obtain ⟨v,hv,hE⟩ := finite_weak_dual_recovers_all_equations (phaseMeasure Ω μ) E e0 bd
  have a := (fieldRepresentative_admissible_iff v).2 hv
  refine (dirichletEnergy_le_action a).trans ?_
  rw [kineticAction_fieldRepresentative]
  exact ENNReal.ofReal_le_ofReal (by linarith)

#print axioms dirichletEnergy_le_finite_weak_dual
#print axioms quadratic_dual_yields_absolute
#print axioms finite_dual_recovers_field
#print axioms finite_weak_dual_recovers_all_equations
end
end WassersteinHarmonicMapUniqueness
