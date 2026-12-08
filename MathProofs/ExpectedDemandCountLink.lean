import MathProofs.ExpectedDemandBernoulli
import MathProofs.ExpectedDemandStochastic
import Mathlib.Algebra.BigOperators.Fin

/-! Bridge from realized qualifying applicants to the exact count bounds. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace ExpectedDemand
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Classical in
def qualifiesBool (t η : ℝ) (z : ℝ × ℝ) : Bool :=
  if qualifies t η z then true else false

theorem measurable_qualifiesBool (t η : ℝ) : Measurable (qualifiesBool t η) :=
  Measurable.ite (measurable_qualifies t η) measurable_const measurable_const

theorem qualBool_prob {Z : Ω → ℝ × ℝ} (t η : ℝ) :
    μ.real ((qualifiesBool t η ∘ Z) ⁻¹' {true}) = μ.real {ω | qualifies t η (Z ω)} := by
  congr 1
  ext ω
  by_cases h : qualifies t η (Z ω) <;> simp [qualifiesBool,h]

theorem qualBool_count {n : ℕ} (Z : Fin n → Ω → ℝ × ℝ) (t η : ℝ) (ω : Ω) :
    boolCount (fun i => qualifiesBool t η (Z i ω)) = (realizedQualifiers Z t η ω).card := by
  classical
  unfold boolCount realizedQualifiers
  have h (i : Fin n) : bitN (qualifiesBool t η (Z i ω)) = (if qualifies t η (Z i ω) then 1 else 0) := by
    by_cases hi : qualifies t η (Z i ω) <;> simp [qualifiesBool,bitN,hi]
  simp_rw [h]
  simp [Finset.sum_boole]

private theorem rival_boolCount {m : ℕ} (Z : Fin (m+1) → Ω → ℝ × ℝ)
    (t η : ℝ) (i : Fin (m+1)) (ω : Ω) :
    boolCount (fun j => qualifiesBool t η (Z (i.succAbove j) ω)) =
      ((realizedQualifiers Z t η ω).erase i).card := by
  classical
  have hfull := qualBool_count Z t η ω
  have hsum : boolCount (fun j => qualifiesBool t η (Z j ω)) =
      bitN (qualifiesBool t η (Z i ω)) +
        boolCount (fun j => qualifiesBool t η (Z (i.succAbove j) ω)) := by
    unfold boolCount
    exact Fin.sum_univ_succAbove _ i
  rw [hsum] at hfull
  by_cases h : qualifies t η (Z i ω)
  · have hm : i ∈ realizedQualifiers Z t η ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hcard := Finset.card_erase_add_one hm
    have hb : bitN (qualifiesBool t η (Z i ω)) = 1 := by simp [qualifiesBool,bitN,h]
    rw [hb] at hfull
    omega
  · have hm : i ∉ realizedQualifiers Z t η ω := by simpa [realizedQualifiers] using h
    simpa [qualifiesBool,bitN,h,Finset.erase_eq_of_notMem hm] using hfull

/-- The manuscript's utilization and admission bounds for actual independent
qualifying value/tie-uniform pairs, not a hypothetical count oracle. -/
theorem stochastic_count_bounds {m : ℕ} {Z : Fin (m+1) → Ω → ℝ × ℝ}
    (hZ : ∀ j, Measurable (Z j)) (hi : iIndepFun Z μ)
    (t η : ℝ) (k : ℕ) (hk : 0 < k) (i : Fin (m+1))
    (s : ℝ) (hs : (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) = s) :
    utilizationFloor (m+1) k s ≤ (∫ ω, utilization k (realizedQualifiers Z t η ω).card ∂μ) ∧
    admissionFloor m k (min s (m : ℝ)) ≤
      (∫ ω, admission k ((realizedQualifiers Z t η ω).erase i).card ∂μ) := by
  classical
  let B : Fin (m+1) → Ω → Bool := fun j => qualifiesBool t η ∘ Z j
  let p : Fin (m+1) → ℝ := fun j => μ.real (B j ⁻¹' {true})
  let r := List.ofFn (fun j => p (i.succAbove j))
  have hB (j : Fin (m+1)) : Measurable (B j) := (measurable_qualifiesBool t η).comp (hZ j)
  have hBI : iIndepFun B μ :=
    hi.comp (fun _ => qualifiesBool t η) (fun _ => measurable_qualifiesBool t η)
  have hp (j : Fin (m+1)) : p j ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one⟩
  have hs' : p i + r.sum = s := by
    calc
      _ = ∑ j, p j := by
        rw [Fin.sum_univ_succAbove p i]
        simp [r,List.sum_ofFn]
      _ = s := by
        rw [← hs, expected_qualifier_count hZ t η]
        apply Finset.sum_congr rfl
        intro j _
        exact qualBool_prob t η
  have hr : ∀ x ∈ r, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact hp (i.succAbove j)
  let e := (finSuccEquiv m).trans (finSuccEquiv' i).symm
  have e0 : e 0 = i := by
    change (finSuccEquiv' i).symm ((finSuccEquiv m) 0) = i
    rw [finSuccEquiv_zero]
    exact (finSuccEquiv' i).injective (by simp)
  have eS (j : Fin m) : e j.succ = i.succAbove j := by
    change (finSuccEquiv' i).symm ((finSuccEquiv m) j.succ) = _
    apply (finSuccEquiv' i).injective
    simp
  have hfull := integral_boolCount_eq_bernCount (fun j => hB (e j))
    (hBI.precomp e.injective) (utilization k)
  have hReorder (ω : Ω) : boolCount (fun j => B (e j) ω) =
      (realizedQualifiers Z t η ω).card := by
    rw [← qualBool_count Z t η ω]
    exact e.sum_comp (fun j => bitN (B j ω))
  have hparams : (List.ofFn (fun j => p (e j))) = p i :: r := by
    rw [List.ofFn_succ,e0]
    congr 1
  have hFull : (∫ ω, utilization k (realizedQualifiers Z t η ω).card ∂μ) =
      bernCount (p i :: r) (utilization k) := by
    rw [hparams] at hfull
    simpa [hReorder] using hfull
  have hrB : iIndepFun (fun j => B (i.succAbove j)) μ := hBI.precomp (Fin.succAbove_right_injective)
  have hRival := integral_boolCount_eq_bernCount (fun j => hB (i.succAbove j)) hrB (admission k)
  have hR : (∫ ω, admission k ((realizedQualifiers Z t η ω).erase i).card ∂μ) =
      bernCount r (admission k) := by
    simpa only [B,r,p,Function.comp_apply,rival_boolCount] using hRival
  have h := count_bounds k hk (p i) r (hp i) hr
  simpa [List.length_ofFn,r,hs',← hFull,← hR] using h

#print axioms stochastic_count_bounds
end
end ExpectedDemand
