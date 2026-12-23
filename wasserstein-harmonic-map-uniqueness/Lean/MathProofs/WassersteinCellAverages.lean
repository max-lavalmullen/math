import MathProofs.WassersteinPowerContinuity

/-! Cell averaging contracts the L¹ error against every step approximant;
the power affinity of the averaged density is exactly the partition sum. -/
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

def partitionStep (C : J → Set X) (v : J → ℝ) (x : X) : ℝ :=
  ∑ j, (C j).indicator (fun _ : X ↦ v j) x

def averaged (ν : Measure X) (C : J → Set X) (f : X → ℝ) : X → ℝ :=
  partitionStep C (fun j ↦ (∫ x in C j, f x ∂ν)/ν.real (C j))

theorem partitionStep_apply_cell (C : J → Set X) (v : J → ℝ)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j)) {j : J} {x : X} (hx : x ∈ C j) :
    partitionStep C v x = v j := by
  classical
  unfold partitionStep
  rw [Finset.sum_eq_single j]
  · rw [indicator_of_mem hx]
  · intro i _ hij
    rw [indicator_of_notMem (fun hi ↦ Set.disjoint_left.mp (hdisj hij) hi hx)]
  · simp

theorem partitionStep_integrable (ν : Measure X) [IsFiniteMeasure ν]
    (C : J → Set X) (hMeas : ∀ j, MeasurableSet (C j)) (v : J → ℝ) :
    Integrable (partitionStep C v) ν := by
  unfold partitionStep
  exact integrable_finset_sum _ (fun j _ ↦ (integrable_const _).indicator (hMeas j))

theorem integral_by_partition (ν : Measure X) (C : J → Set X)
    (hcover : ⋃ j, C j = univ) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hMeas : ∀ j, MeasurableSet (C j)) {f : X → ℝ} (hf : Integrable f ν) :
    (∫ x, f x ∂ν) = ∑ j, ∫ x in C j, f x ∂ν := by
  rw [← setIntegral_univ, ← hcover, integral_iUnion hMeas hdisj hf.integrableOn,tsum_fintype]

theorem averaged_approximates_in_L1 (ν : Measure X) [IsFiniteMeasure ν]
    (C : J → Set X) (hcover : ⋃ j, C j = univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hMeas : ∀ j, MeasurableSet (C j)) (hvol : ∀ j, 0 < ν.real (C j))
    {f : X → ℝ} (hf : Integrable f ν) (v : J → ℝ) :
    (∫ x, |averaged ν C f x-f x| ∂ν) ≤ 2*(∫ x, |f x-partitionStep C v x| ∂ν) := by
  let g := averaged ν C f
  let s := partitionStep C v
  have hg : Integrable g ν := partitionStep_integrable ν C hMeas _
  have hs : Integrable s ν := partitionStep_integrable ν C hMeas _
  have hcell (j : J) : (∫ x in C j, |g x-s x| ∂ν) ≤ ∫ x in C j, |f x-s x| ∂ν := by
    let w := ν.real (C j)
    have hw : 0 < w := hvol j
    let u := (∫ x in C j, f x ∂ν)
    have hg_eq (x : X) (hx : x ∈ C j) : g x = u/w :=
      partitionStep_apply_cell C _ hdisj hx
    have hs_eq (x : X) (hx : x ∈ C j) : s x = v j :=
      partitionStep_apply_cell C _ hdisj hx
    rw [setIntegral_congr_fun (hMeas j) (show EqOn (fun x ↦ |g x-s x|)
      (fun _ ↦ |u/w-v j|) (C j) from fun x hx ↦ by dsimp only; rw [hg_eq x hx,hs_eq x hx])]
    rw [setIntegral_const,smul_eq_mul]
    have he : w*|u/w-v j| = |u-w*v j| := by
      calc
        _ = |w| * |u/w-v j| := by rw [abs_of_nonneg hw.le]
        _ = |w*(u/w-v j)| := (abs_mul _ _).symm
        _ = _ := by congr 1; field_simp [hw.ne']
    change w*|u/w-v j| ≤ _
    rw [he, show u-w*v j = ∫ x in C j, (f x-s x) ∂ν by
      rw [integral_sub hf.integrableOn hs.integrableOn]
      have hsI : (∫ x in C j, s x ∂ν) = w*v j := by
        rw [setIntegral_congr_fun (hMeas j) hs_eq,setIntegral_const,smul_eq_mul]
      rw [hsI]]
    exact abs_integral_le_integral_abs
  have hgs : Integrable (fun x ↦ |g x-s x|) ν := (hg.sub hs).abs
  have hfs : Integrable (fun x ↦ |f x-s x|) ν := (hf.sub hs).abs
  have htotal : (∫ x, |g x-s x| ∂ν) ≤ ∫ x, |f x-s x| ∂ν := by
    rw [integral_by_partition ν C hcover hdisj hMeas hgs,
      integral_by_partition ν C hcover hdisj hMeas hfs]
    exact Finset.sum_le_sum fun j _ ↦ hcell j
  calc
    _ ≤ ∫ x, (|g x-s x|+|f x-s x|) ∂ν := by
      apply integral_mono (hg.sub hf).abs (hgs.add hfs)
      intro x
      change |g x-f x| ≤ |g x-s x|+|f x-s x|
      rw [abs_sub_comm (f x) (s x)]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [integral_add hgs hfs]
      change _ ≤ 2*(∫ x, |f x-s x| ∂ν)
      linarith

theorem affinity_deficit_bound_by_step_L1 {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : μ ≪ ν)
    (C : J → Set X) (hcover : ⋃ j, C j = univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hMeas : ∀ j, MeasurableSet (C j)) (hvol : ∀ j, 0 < ν.real (C j))
    (v : J → ℝ) :
    (∑ j, cellDeficit β μ ν (C j)) ≤
      (2*(∫ x, |realDensity μ ν x-partitionStep C v x| ∂ν))^β *
        (ν.real univ)^(1-β) := by
  let f := realDensity μ ν
  let g := averaged ν C f
  have hf : Integrable f ν := integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (μ := μ) (ν := ν) (s := univ) (measure_ne_top _ _))
  have hfn (x : X) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hg : Integrable g ν := partitionStep_integrable ν C hMeas _
  have hg_const (j : J) (x : X) (hx : x ∈ C j) : g x = μ.real (C j)/ν.real (C j) := by
    have H := partitionStep_apply_cell C (fun j ↦ (∫ x in C j, f x ∂ν)/ν.real (C j)) hdisj hx
    change g x = _ at H
    rw [H]
    change (∫ x in C j, f x ∂ν) / ν.real (C j) = _
    rw [show (∫ x in C j, f x ∂ν) = μ.real (C j) from Measure.setIntegral_toReal_rnDeriv' hac (hMeas j)]
  have hgn (x : X) : 0 ≤ g x := by
    have hx : x ∈ ⋃ j, C j := by rw [hcover]; exact mem_univ _
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [hg_const j x hj]
    exact div_nonneg measureReal_nonneg (hvol j).le
  have hw : (∫ x, (g x)^β ∂ν) = ∑ j, cellWeight β μ ν (C j) := by
    rw [integral_by_partition ν C hcover hdisj hMeas (integrable_power_nonneg hβ.le hβ'.le ν hg hgn)]
    apply Finset.sum_congr rfl
    intro j _
    rw [setIntegral_congr_fun (hMeas j) (show EqOn (fun x ↦ (g x)^β)
      (fun _ ↦ (μ.real (C j)/ν.real (C j))^β) (C j) from fun x hx ↦ by dsimp only; rw [hg_const j x hx]),
      setIntegral_const, smul_eq_mul,cellWeight,Real.div_rpow measureReal_nonneg (hvol j).le]
    set b := ν.real (C j)
    have hb : 0 < b := hvol j
    rw [show 1-β = 1+(-β) by ring,Real.rpow_add hb,Real.rpow_one,Real.rpow_neg hb.le]
    ring
  rw [show (∑ j, cellDeficit β μ ν (C j)) =
      (∫ x, (g x)^β ∂ν)-(∫ x, (f x)^β ∂ν) by
    unfold cellDeficit
    rw [Finset.sum_sub_distrib, ← cellAffinityReal_partition hβ hβ' μ ν C hcover hdisj hMeas,
      cellAffinityReal_density_integral hβ hβ' μ ν univ, setIntegral_univ, hw]]
  refine (le_abs_self _).trans ((integrated_power_difference hβ hβ' ν hg hf hgn hfn).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _)
      (averaged_approximates_in_L1 ν C hcover hdisj hMeas hvol hf v) hβ.le)
    (Real.rpow_nonneg measureReal_nonneg _)

#print axioms averaged_approximates_in_L1
#print axioms affinity_deficit_bound_by_step_L1

end
end WassersteinHarmonicMapUniqueness
