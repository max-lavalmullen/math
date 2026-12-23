import MathProofs.WassersteinGaussianLabelSlabFibers
import MathProofs.WassersteinDyadicSlabControl
import MathProofs.WassersteinGaussianHeatDefectLocal

/-! Integrate the genuine kinetic defect and extend the small-time
logarithmic bound to the first (top) dyadic slab by total energy. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem realHeatSourceKinetic_local_log_bound {d q : ℕ} {Ω U : Set (Coord d)}
    (hΩ : IsOpen Ω) (hUopen : IsOpen U) (hU : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    {D : Set (Coord q)} (hn : D.Nonempty) (hD : IsCompact D) (cD : Convex ℝ D)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ] [IsFiniteMeasure (phaseMeasure Ω κ)]
    (hκ : ∀ x, κ x Dᶜ = 0) (hMin : InteriorKineticMinimum Ω D κ)
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (hvMin : kineticAction Ω κ v = dirichletEnergy Ω κ) (mv : ∀ i, Measurable (v i)) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t > 0,
      (∫ x in U, realHeatSourceKinetic κ (v i) x t) ≤ C*(t*(1+|Real.log t|)) := by
  let V := (volume : Measure (Coord d)).restrict U
  have UΩ : U ⊆ Ω := subset_closure.trans hUΩ
  have iE (a : Fin d) : Integrable (sourceFiberEnergy κ (v a)) V :=
    (admissibleVelocity_fiber_sq UΩ hv a (mv a)).1
  have fa : ∀ᵐ x ∂V, ∀ a : Fin d, ∀ j : Fin q, MemLp (fun y ↦ v a (x,y) j) 2 (κ x) :=
    ae_all_iff.mpr fun a ↦ (admissibleVelocity_fiber_sq UΩ hv a (mv a)).2
  obtain ⟨C0,hC0,B⟩ := gaussianHeatDefect_local_log_bound hΩ hUopen hU hUΩ hn hD cD hκ hMin hv hvMin mv
  let e := ∫ x,sourceFiberEnergy κ (v i) x ∂V
  have e0 : 0 ≤ e :=
    integral_nonneg fun x ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ sq_nonneg _
  refine ⟨C0+2*e,by positivity,?_⟩
  intro t ht
  let k (a : Fin d) (x : Coord d) := realHeatSourceKinetic κ (v a) x t
  have kd (a : Fin d) : ∀ᵐ x ∂V, 0 ≤ k a x ∧ k a x ≤ sourceFiberEnergy κ (v a) x :=
    fa.mono fun x hx ↦ realHeatSourceKinetic_dom κ (mv a) x (hx a) ht
  have ik (a : Fin d) : Integrable (k a) V := by
    have m : Measurable (k a) := (realHeatSourceKinetic_measurable κ (mv a)).comp
      (measurable_id.prodMk (measurable_const (a:=t)))
    exact (iE a).mono' m.aestronglyMeasurable
      ((kd a).mono fun x h ↦ by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2)
  have K0 : 0 ≤ t*(1+|Real.log t|) := by positivity
  change (∫ x,k i x ∂V) ≤ _
  by_cases h : t ≤ 1/2
  · let s := Real.toNNReal t
    have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
    have eqs : (s:ℝ) = t := Real.coe_toNNReal _ ht.le
    have F := B s hs (eqs ▸ h)
    have W : (∫ x,∑ a : Fin d,k a x ∂V) ≤ C0*(t*(1+|Real.log t|)) := by
      simpa only [k,realHeatSourceKinetic,realHeatSourceCoordinateDefect_agrees κ _ _ _ ht,
        eqs,mul_assoc,exactHeatDefect] using F
    have dn := ae_all_iff.mpr (fun a : Fin d ↦ (kd a).mono fun _ hh ↦ hh.1)
    have N : (∫ x,k i x ∂V) ≤ ∫ x,∑ a : Fin d,k a x ∂V :=
      integral_mono_ae (ik i) (integrable_finset_sum _ fun a _ ↦ ik a)
        (dn.mono fun x hx ↦ Finset.single_le_sum (fun a _ ↦ hx a) (Finset.mem_univ i))
    exact (N.trans W).trans (mul_le_mul_of_nonneg_right (by linarith) K0)
  · have E : (∫ x,k i x ∂V) ≤ e := integral_mono_ae (ik i) (iE i) ((kd i).mono fun _ hh ↦ hh.2)
    have HH : (1/2:ℝ) ≤ t*(1+|Real.log t|) := by
      calc
        _ ≤ t := le_of_lt (lt_of_not_ge h)
        _ ≤ _ := by nlinarith [mul_nonneg ht.le (abs_nonneg (Real.log t))]
    have M := mul_le_mul_of_nonneg_left HH (show 0 ≤ C0+2*e by positivity)
    exact E.trans (by linarith)

#print axioms realHeatSourceKinetic_local_log_bound
end
end WassersteinHarmonicMapUniqueness
