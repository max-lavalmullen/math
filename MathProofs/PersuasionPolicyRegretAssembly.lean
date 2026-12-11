import MathProofs.PersuasionEmpiricalObjectiveConcentration

/-! Unconditional regret accounting for the exploration/exploitation
split. Bad estimation is charged under the full history law, not the
law conditional on when exploration ends. -/
namespace JointPriorBiasPersuasion
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

theorem one_round_split_expectation (E bad : Set Ω) (hE : MeasurableSet E) (hb : MeasurableSet bad)
    (r : Ω → ℝ) (hi : Integrable r ν) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hcap : ∀ ω,r ω≤B) (hgood : ∀ ω,ω∉E → ω∉bad → r ω≤C) :
    ∫ ω,r ω ∂ν ≤ B*ν.real E+C+B*ν.real bad := by
  let f : Ω → ℝ := E.indicator (fun _ ↦ B)
  let g : Ω → ℝ := bad.indicator (fun _ ↦ B)
  have hf : Integrable f ν := (integrable_const _).indicator hE
  have hg : Integrable g ν := (integrable_const _).indicator hb
  have hh : (∫ ω,r ω ∂ν) ≤ ∫ ω,f ω+C+g ω ∂ν := by
    apply integral_mono hi ((hf.add (integrable_const C)).add hg)
    intro ω
    change r ω ≤ f ω+C+g ω
    by_cases h : ω∈E
    · have hnon : 0≤g ω := by by_cases H : ω∈bad <;> simp [g,H,hB]
      simp only [f,indicator_of_mem h]
      linarith [hcap ω]
    · by_cases H : ω∈bad
      · simp only [f,g,indicator_of_notMem h,indicator_of_mem H,zero_add]
        linarith [hcap ω]
      · simpa [f,g,h,H] using hgood ω h H
  let k : Ω → ℝ := fun _ ↦ C
  have hk : Integrable k ν := integrable_const C
  change (∫ ω,r ω ∂ν) ≤ ∫ ω,((f+k)+g) ω ∂ν at hh
  rw [integral_add' (hf.add hk) hg,integral_add' hf hk] at hh
  unfold f g k at hh
  rw [integral_indicator_const _ hE,integral_indicator_const _ hb,integral_const,
    measureReal_univ_eq_one,one_smul,smul_eq_mul,smul_eq_mul] at hh
  linarith

theorem bounded_explore_and_geometric_bad_imply_logarithmic_regret
    (T : ℕ) (hT : 1≤T)
    (E bad : ℕ → Set Ω) (hE : ∀ t, MeasurableSet (E t)) (hBad : ∀ t, MeasurableSet (bad t))
    (r : ℕ → Ω → ℝ) (hr : ∀ t, Integrable (r t) ν)
    (B C K D s : ℝ) (hB : 0≤B) (hC : 0≤C) (hK : 0≤K) (hD : 0≤D) (hs : 0<s) (hs1 : s≤1)
    (hcap : ∀ t ω,r t ω≤B)
    (hgood : ∀ t ω,ω∉E t → ω∉bad t → r t ω≤C/(T:ℝ))
    (hexplore : ∑ t∈Finset.range T,ν.real (E t)≤K*Real.log (2*(T:ℝ)))
    (hbad : ∀ t ∈ Finset.range T,ν.real (bad t)≤D*(1-s)^t) :
    (∑ t∈Finset.range T, ∫ ω,r t ω ∂ν) ≤
      (B*K+(C+B*D/s)/Real.log 2)*Real.log (2*(T:ℝ)) := by
  have hT0 : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have hC0 : 0≤C/(T:ℝ) := div_nonneg hC hT0.le
  have H : (∑ t∈Finset.range T, ∫ ω,r t ω ∂ν) ≤
      ∑ t∈Finset.range T,(B*ν.real (E t)+C/(T:ℝ)+B*ν.real (bad t)) :=
    Finset.sum_le_sum fun t _ ↦ one_round_split_expectation (E t) (bad t) (hE t) (hBad t)
      (r t) (hr t) hB hC0 (hcap t) (hgood t)
  have he : (∑ t∈Finset.range T,(B*ν.real (E t)+C/(T:ℝ)+B*ν.real (bad t))) =
      B*(∑ t∈Finset.range T,ν.real (E t)) +
      ∑ t∈Finset.range T,(C/(T:ℝ)+B*ν.real (bad t)) := by
    simp only [Finset.sum_add_distrib,Finset.mul_sum]
    ring
  rw [he] at H
  have hbadTotal := sum_exploitation_regret_bound T
    (fun t ↦ C/(T:ℝ)+B*ν.real (bad t)) (fun t ↦ ν.real (bad t))
    hs hs1 hB hD hbad (fun _ _ ↦ le_rfl)
  have hCeq : (T:ℝ)*(C/(T:ℝ))=C := by field_simp [hT0.ne']
  rw [hCeq] at hbadTotal
  let L := Real.log (2*(T:ℝ))
  have hlog0 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2≤L := by
    apply Real.log_le_log (by norm_num)
    have H1 : (1:ℝ)≤T := by exact_mod_cast hT
    linarith
  have hc0 : 0≤C+B*D/s := by positivity
  have hr' : C+B*D/s≤((C+B*D/s)/Real.log 2)*L := by
    calc
      _ = (C+B*D/s)*1 := by ring
      _ ≤ (C+B*D/s)*(L/Real.log 2) := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hlog0).2 (by simpa using hlog)) hc0
      _ = _ := by ring
  have hExp := mul_le_mul_of_nonneg_left hexplore hB
  change (∑ t∈Finset.range T,∫ ω,r t ω ∂ν) ≤
      (B*K+(C+B*D/s)/Real.log 2)*L
  nlinarith only [H,hbadTotal,hr',hExp]

#print axioms one_round_split_expectation
#print axioms bounded_explore_and_geometric_bad_imply_logarithmic_regret

end
end JointPriorBiasPersuasion
