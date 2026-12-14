import MathProofs.WassersteinFiniteDualRecovery
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The finite dual norm is exactly the phase integral of the sum of
squared target derivatives of the grouped original weak tests. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {Ω : Set (Coord d)}

def rieszComponent (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (t : WeakTest Ω q) (j : Fin q) : Lp ℝ 2 ρ :=
  (directionalTest_memLp ρ t.ψ t.smooth t.compact (0,Pi.single j 1)).toLp _

theorem weakRieszTest_eq_coordinates (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (t : WeakTest Ω q) :
    weakRieszTest ρ t =
      (WithLp.equiv 2 _).symm (fun k : Fin d×Fin q ↦ if k.1 = t.i then rieszComponent ρ t k.2 else 0) := by
  classical
  let V : HilbertField ρ := (WithLp.equiv 2 _).symm
    (fun k : Fin d × Fin q ↦ if k.1 = t.i then rieszComponent ρ t k.2 else 0)
  have Ve (k : Fin d × Fin q) : V k = if k.1 = t.i then rieszComponent ρ t k.2 else 0 := rfl
  apply (InnerProductSpace.toDual ℝ (HilbertField ρ)).injective
  ext v
  change ⟪weakRieszTest ρ t,v⟫_ℝ = ⟪V,v⟫_ℝ
  rw [weakRieszTest_eval,PiLp.inner_apply,Fintype.sum_prod_type,weakFieldOperator,ContinuousLinearMap.sum_apply]
  simp only [Ve]
  rw [Finset.sum_eq_single t.i]
  · simp only [ite_true,ContinuousLinearMap.comp_apply,PiLp.proj_apply]
    rfl
  · intro i _ hi
    simp [hi]
  · simp

theorem weakRieszTest_component_ae (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (t : WeakTest Ω q) (i : Fin d) (j : Fin q) :
    ∀ᵐ z ∂ρ, weakRieszTest ρ t (i,j) z =
      if i = t.i then fderiv ℝ t.ψ z (0,Pi.single j 1) else 0 := by
  classical
  rw [weakRieszTest_eq_coordinates]
  change ∀ᵐ z ∂ρ, (if i = t.i then rieszComponent ρ t j else 0) z = _
  by_cases e : i=t.i
  · simp only [if_pos e]
    exact (directionalTest_memLp ρ t.ψ t.smooth t.compact (0,Pi.single j 1)).coeFn_toLp
  · simp only [if_neg e]
    exact Lp.coeFn_zero ℝ 2 ρ

open Classical in
def weakJointTest (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (p : Phase d q) : ℝ :=
  ∑ t ∈ c.support, if t.i = i then c t * t.ψ p else 0

theorem weakJointTest_contDiff (c : WeakTest Ω q →₀ ℝ) (i : Fin d) :
    ContDiff ℝ ∞ (weakJointTest c i) := by
  classical
  unfold weakJointTest
  apply ContDiff.sum
  intro t _
  by_cases h : t.i=i
  · simpa only [if_pos h] using (contDiff_const (c:=c t)).mul t.smooth
  · simp only [if_neg h]; exact contDiff_const

theorem weakJointTest_fderiv (c : WeakTest Ω q →₀ ℝ) (i : Fin d)
    (p e : Phase d q) :
    fderiv ℝ (weakJointTest c i) p e =
      ∑ t ∈ c.support, if t.i = i then c t * fderiv ℝ t.ψ p e else 0 := by
  classical
  have sm (t : WeakTest Ω q) : DifferentiableAt ℝ
      (fun z : Phase d q ↦ if t.i=i then c t*t.ψ z else 0) p := by
    by_cases H : t.i=i <;> simp only [H,if_true,if_false]
    · exact (differentiableAt_const _).mul (t.smooth.differentiable (by simp) _)
    · exact differentiableAt_const _
  unfold weakJointTest
  rw [fderiv_fun_sum (fun t _ ↦ sm t),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  by_cases H : t.i=i
  · simp only [H,if_true]
    have hd := (t.smooth.differentiable (by simp) p).hasFDerivAt.const_mul (c t)
    rw [hd.fderiv]
    rfl
  · simp [H]

theorem weakJointTest_combo_ae (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (c : WeakTest Ω q →₀ ℝ) (i : Fin d) (j : Fin q) :
    ∀ᵐ z ∂ρ, dualCombo (weakRieszTest ρ) c (i,j) z =
      fderiv ℝ (weakJointTest c i) z (0,Pi.single j 1) := by
  classical
  let T := PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin d×Fin q ↦ Lp ℝ 2 ρ) (i,j)
  have Q : T (dualCombo (weakRieszTest ρ) c) =
      ∑ t ∈ c.support, c t • (weakRieszTest ρ t (i,j)) := by
    unfold dualCombo
    rw [Finsupp.linearCombination_apply]
    simp only [Finsupp.sum,map_sum,map_smul,T,PiLp.proj_apply]
  have aeSum : ∀ᵐ z ∂ρ, (∑ t ∈ c.support, c t • (weakRieszTest ρ t (i,j))) z =
      ∑ t ∈ c.support, c t * (weakRieszTest ρ t (i,j)) z := by
    have sumAE (S : Finset (WeakTest Ω q)) :
        ∀ᵐ z ∂ρ, (∑ t ∈ S, c t • weakRieszTest ρ t (i,j)) z =
          ∑ t ∈ S, c t * weakRieszTest ρ t (i,j) z := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using Lp.coeFn_zero ℝ 2 ρ
      | insert t S ht ih =>
        simp only [Finset.sum_insert ht]
        filter_upwards [Lp.coeFn_add (c t • weakRieszTest ρ t (i,j))
          (∑ u ∈ S, c u • weakRieszTest ρ u (i,j)),
          Lp.coeFn_smul (c t) (weakRieszTest ρ t (i,j)),ih] with z ha hb hh
        exact ha.trans (congrArg₂ (·+·) hb hh)
    exact sumAE _
  have ht : ∀ᵐ z ∂ρ, ∀ t ∈ c.support, weakRieszTest ρ t (i,j) z =
      if i=t.i then fderiv ℝ t.ψ z (0,Pi.single j 1) else 0 :=
    (Filter.eventually_all_finset c.support).2 (fun t _ ↦ weakRieszTest_component_ae ρ t i j)
  filter_upwards [aeSum,ht]
    with z hz ht
  change T (dualCombo (weakRieszTest ρ) c) z = _
  rw [Q,hz,weakJointTest_fderiv]
  apply Finset.sum_congr rfl
  intro t ht'
  rw [ht t ht']
  by_cases e : i=t.i <;> simp [e,eq_comm (a:=t.i) (b:=i)]

theorem weakJointTest_combo_norm_sq (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (c : WeakTest Ω q →₀ ℝ) :
    ‖dualCombo (weakRieszTest ρ) c‖^2 =
      ∫ z, ∑ i : Fin d, ∑ j : Fin q,
        (fderiv ℝ (weakJointTest c i) z (0,Pi.single j 1))^2 ∂ρ := by
  rw [hilbertField_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i : Fin d ↦ ae_all_iff.mpr (fun j : Fin q ↦
      weakJointTest_combo_ae ρ c i j))] with z hz
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [fieldRepresentative,hz i j]

theorem weakJointTest_support (c : WeakTest Ω q →₀ ℝ) :
    ∃ C : Set (Coord d), IsCompact C ∧ C ⊆ Ω ∧
      ∀ i x, x ∉ C → ∀ y, weakJointTest c i (x,y) = 0 := by
  classical
  let C := ⋃ t ∈ c.support, Prod.fst '' tsupport t.ψ
  refine ⟨C,?_,?_,?_⟩
  · exact c.support.finite_toSet.isCompact_biUnion (fun t _ ↦ t.compact.isCompact.image continuous_fst)
  · intro x hx
    change x ∈ ⋃ t ∈ c.support, Prod.fst '' tsupport t.ψ at hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    obtain ⟨_,⟨w,hw,rfl⟩⟩ := mem_iUnion.mp ht
    exact (t.in_source hw).1
  · intro i x hx y
    unfold weakJointTest
    apply Finset.sum_eq_zero
    intro t ht
    have h : t.ψ (x,y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hx (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht,mem_image_of_mem _ h⟩⟩)
    by_cases e : t.i=i <;> simp [e,h]

theorem weakJointTest_combo_rhs (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (c : WeakTest Ω q →₀ ℝ) :
    dualRhs (weakFieldRhs ρ) c =
      -(∫ z, ∑ i : Fin d, fderiv ℝ (weakJointTest c i) z (Pi.single i 1,0) ∂ρ) := by
  classical
  have sg (z : Phase d q) :
      (∑ i : Fin d, fderiv ℝ (weakJointTest c i) z (Pi.single i 1,0)) =
        ∑ t ∈ c.support, c t * fderiv ℝ t.ψ z (Pi.single t.i 1,0) := by
    simp only [weakJointTest_fderiv]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_eq_single t.i]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  simp_rw [sg]
  rw [integral_finset_sum _ (fun t _ ↦
    ((directionalTest_memLp ρ t.ψ t.smooth t.compact (Pi.single t.i 1,0)).integrable
      (by norm_num)).const_mul _)]
  unfold dualRhs weakFieldRhs
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_neg,Finset.sum_neg_distrib,integral_const_mul]

theorem weakJointTest_compact (c : WeakTest Ω q →₀ ℝ) (i : Fin d) :
    HasCompactSupport (weakJointTest c i) := by
  classical
  have H (S : Finset (WeakTest Ω q)) :
      HasCompactSupport (fun p ↦ ∑ t ∈ S, if t.i=i then c t*t.ψ p else 0) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.intro' isCompact_empty isClosed_empty (fun _ _ ↦ rfl) : HasCompactSupport (0 : Phase d q → ℝ))
    | insert t S ht ih =>
      have h : HasCompactSupport (fun p : Phase d q ↦ if t.i=i then c t*t.ψ p else 0) := by
        by_cases k : t.i=i
        · simpa only [if_pos k] using t.compact.mul_left (f:=fun _ ↦ c t)
        · simpa only [if_neg k] using (HasCompactSupport.intro' isCompact_empty isClosed_empty (fun _ _ ↦ rfl) : HasCompactSupport (0 : Phase d q → ℝ))
      simp only [Finset.sum_insert ht]
      exact h.add ih
  exact H _

#print axioms weakJointTest_compact
#print axioms weakJointTest_contDiff
#print axioms weakJointTest_support
#print axioms weakJointTest_combo_rhs
#print axioms weakRieszTest_eq_coordinates
#print axioms weakJointTest_fderiv
#print axioms weakJointTest_combo_norm_sq
end
end WassersteinHarmonicMapUniqueness
