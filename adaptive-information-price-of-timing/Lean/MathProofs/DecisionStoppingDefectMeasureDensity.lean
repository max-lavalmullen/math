import Mathlib
namespace DecisionStoppingDefect.MeasureDensity
open MeasureTheory Filter Finset
open scoped MeasureTheory
noncomputable section
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional expectation preserves a.e. unit bounds without
requiring the underlying probability space to be standard Borel. -/
theorem condExp_unit (m : MeasurableSpace Ω) (hm:m ≤ m₀) (f:Ω→ℝ)
    (I:Integrable f μ) (B:∀ᵐ x ∂μ, 0≤f x ∧ f x≤1) :
    ∀ᵐ x ∂μ,0≤(μ[f|m]) x ∧ (μ[f|m]) x≤1 := by
  have L:0≤ᵐ[μ] f:=B.mono fun x H=>H.1
  have U:f≤ᵐ[μ] (fun _=> (1:ℝ)):=B.mono fun x H=>H.2
  have H:=condExp_nonneg (m:=m) L
  have J:=condExp_mono (m:=m) I (integrable_const (1:ℝ)) U
  rw [condExp_const hm] at J
  filter_upwards [H,J] with x h j
  exact ⟨h,j⟩

theorem unit_mul_integrable (f g:Ω→ℝ)
    (I:Integrable f μ) (J:Integrable g μ)
    (F:∀ᵐ x ∂μ,0≤f x ∧ f x≤1) (G:∀ᵐ x ∂μ,0≤g x ∧ g x≤1):
    Integrable (f*g) μ := by
  apply Integrable.of_bound (I.aestronglyMeasurable.mul J.aestronglyMeasurable) 1
  filter_upwards [F,G] with x A B
  change ‖f x*g x‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg A.1 B.1)]
  exact (mul_le_mul_of_nonneg_right A.2 B.1).trans (by simpa using B.2)

/-- Self-adjointness on bounded real tests, proved directly from the
conditional expectation pull-out property. -/
theorem bounded_projection_pair (m:MeasurableSpace Ω) (hm:m ≤ m₀) (f g:Ω→ℝ)
    (I:Integrable f μ) (J:Integrable g μ)
    (F:∀ᵐ x ∂μ,0≤f x ∧ f x≤1) (G:∀ᵐ x ∂μ,0≤g x ∧ g x≤1):
    (∫ x,f x*(μ[g|m]) x ∂μ) = ∫ x,(μ[f|m]) x*g x ∂μ := by
  have F':=condExp_unit m hm f I F
  have G':=condExp_unit m hm g J G
  have A:=unit_mul_integrable f (μ[g|m]) I integrable_condExp F G'
  have B:=unit_mul_integrable (μ[f|m]) g integrable_condExp J F' G
  have L:=condExp_mul_of_stronglyMeasurable_right
    (m:=m) (stronglyMeasurable_condExp (μ:=μ) (f:=g)) A I
  have R:=condExp_mul_of_stronglyMeasurable_left
    (m:=m) (stronglyMeasurable_condExp (μ:=μ) (f:=f)) B J
  calc
    _ = ∫ x,(μ[f*(μ[g|m])|m]) x ∂μ := (integral_condExp hm).symm
    _ = ∫ x,(μ[f|m]) x*(μ[g|m]) x ∂μ := integral_congr_ae L
    _ = ∫ x,(μ[(μ[f|m])*g|m]) x ∂μ := (integral_congr_ae R).symm
    _ = _ := integral_condExp hm

variable {T:Type*} [Fintype T]
def density (F:T→MeasurableSpace Ω) (w:T→Ω→ℝ) (μ:Measure Ω) : Ω→ℝ :=
  fun x=>∑ t,(μ[w t|F t]) x

/-- For any measurable random allocation of a stopping time (including
a deterministic selector's indicator weights), posterior resampling
has an actual probability density with respect to the original law. -/
theorem density_bounds (F:T→MeasurableSpace Ω) (H:∀ t,F t ≤ m₀)
    (w:T→Ω→ℝ) (I:∀ t,Integrable (w t) μ)
    (B:∀ t,∀ᵐ x ∂μ,0≤w t x ∧ w t x≤1)
    (W:∀ᵐ x ∂μ,∑ t,w t x=1):
    Integrable (density F w μ) μ ∧
    (∀ᵐ x ∂μ,0≤density F w μ x ∧ density F w μ x≤Fintype.card T) ∧
    (∫ x,density F w μ x ∂μ)=1 := by
  have BI(t:T):∀ᵐ x ∂μ,0≤(μ[w t|F t]) x ∧ (μ[w t|F t]) x≤1 :=
    condExp_unit (F t) (H t) (w t) (I t) (B t)
  have All:∀ᵐ x ∂μ,∀ t,0≤(μ[w t|F t]) x ∧ (μ[w t|F t]) x≤1 := ae_all_iff.mpr BI
  refine ⟨integrable_finset_sum _ (fun t _=>integrable_condExp),?_,?_⟩
  · filter_upwards [All] with x A
    unfold density
    refine ⟨sum_nonneg (fun t _=>(A t).1),?_⟩
    calc
      _ ≤ ∑ _t:T,(1:ℝ) := sum_le_sum (fun t _=>(A t).2)
      _ = _ := by simp
  · unfold density
    rw [integral_finset_sum _ (fun t _=>integrable_condExp)]
    simp_rw [integral_condExp (H _)]
    rw [←integral_finset_sum _ (fun t _=>I t)]
    calc
      _ = ∫ _x, (1:ℝ) ∂μ := integral_congr_ae W
      _ = _ := by simp

/-- Exact selection/test identity for arbitrary probability spaces.
No regular conditional probability, atoms, or countable generation
requirement is used. -/
theorem resampled_test_identity (F:T→MeasurableSpace Ω) (H:∀ t,F t ≤ m₀)
    (w:T→Ω→ℝ) (I:∀ t,Integrable (w t) μ)
    (B:∀ t,∀ᵐ x ∂μ,0≤w t x ∧ w t x≤1)
    (g:Ω→ℝ) (J:Integrable g μ) (G:∀ᵐ x ∂μ,0≤g x ∧ g x≤1):
    (∫ x,∑ t,w t x*(μ[g|F t]) x ∂μ) = ∫ x,density F w μ x*g x ∂μ := by
  have L(t:T):Integrable (fun x=>w t x*(μ[g|F t]) x) μ :=
    unit_mul_integrable _ _ (I t) integrable_condExp (B t) (condExp_unit (F t) (H t) g J G)
  have R(t:T):Integrable (fun x=>(μ[w t|F t]) x*g x) μ :=
    unit_mul_integrable _ _ integrable_condExp J (condExp_unit (F t) (H t) _ (I t) (B t)) G
  unfold density
  simp_rw [sum_mul]
  rw [integral_finset_sum _ (fun t _=>L t),integral_finset_sum _ (fun t _=>R t)]
  apply sum_congr rfl
  intro t _
  exact bounded_projection_pair (F t) (H t) (w t) g (I t) J (B t) G

#print axioms condExp_unit
#print axioms bounded_projection_pair
#print axioms density_bounds
#print axioms resampled_test_identity
end
end DecisionStoppingDefect.MeasureDensity
