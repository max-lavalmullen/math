import MathProofs.ExpectedDemand
import MathProofs.ExpectedDemandCalibration
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FunProp

/-! Stochastic threshold rules, calibration, and payoff decomposition. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace ExpectedDemand
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {n : ℕ}

/-- Actual threshold predicate applied to one value/tie-uniform pair. -/
def qualifies (t η : ℝ) (z : ℝ × ℝ) : Prop :=
  t < z.1 ∨ z.1 = t ∧ z.2 ≤ η

theorem measurable_qualifies (t η : ℝ) :
    MeasurableSet {z : ℝ × ℝ | qualifies t η z} := by
  exact (measurable_fst measurableSet_Ioi).union
    ((measurable_fst (measurableSet_singleton t)).inter
      (measurable_snd measurableSet_Iic))

open Classical in
def qualifiesIndicator (t η : ℝ) (z : ℝ × ℝ) : ℝ :=
  if qualifies t η z then 1 else 0

theorem measurable_qualifiesIndicator (t η : ℝ) : Measurable (qualifiesIndicator t η) := by
  exact Measurable.ite (measurable_qualifies t η) measurable_const measurable_const

open Classical in
def realizedQualifiers (Z : Fin n → Ω → ℝ × ℝ) (t η : ℝ) (ω : Ω) : Finset (Fin n) :=
  Finset.univ.filter fun i => qualifies t η (Z i ω)

private theorem sum_indicator_erase {Z : Fin n → Ω → ℝ × ℝ}
    (i : Fin n) (t η : ℝ) (ω : Ω) :
    (∑ j ∈ Finset.univ.erase i, qualifiesIndicator t η (Z j ω)) =
      (((realizedQualifiers Z t η ω).erase i).card : ℝ) := by
  classical
  unfold qualifiesIndicator realizedQualifiers
  rw [← Finset.sum_filter]
  have h : (Finset.univ.erase i).filter (fun j => qualifies t η (Z j ω)) =
      (Finset.univ.filter (fun j => qualifies t η (Z j ω))).erase i := by
    ext j
    simp [and_comm]
  rw [h]
  simp

/-- The focal excess and the (real-valued) rivals' actual admission chance
are independent whenever the value/uniform pairs are mutually independent. -/
theorem indep_excess_rival_admission {Z : Fin n → Ω → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (t η : ℝ) (k : ℕ) (i : Fin n) :
    IndepFun (fun ω => max ((Z i ω).1 - t) 0)
      (fun ω => admission k ((realizedQualifiers Z t η ω).erase i).card) μ := by
  classical
  let g : Fin n → (ℝ × ℝ) → ℝ := fun j =>
    if j = i then fun z => max (z.1 - t) 0 else qualifiesIndicator t η
  have hg (j : Fin n) : Measurable (g j) := by
    by_cases hj : j = i
    · simpa [g,hj] using (measurable_fst.sub_const t).max
        (measurable_const : Measurable fun _ : ℝ × ℝ => (0 : ℝ))
    · simpa [g,hj] using measurable_qualifiesIndicator t η
  let Y : Fin n → Ω → ℝ := fun j => g j ∘ Z j
  have hY := hi.comp g hg
  have hm (j : Fin n) : Measurable (Y j) := (hg j).comp (hZ j)
  have hr := (hY.indepFun_finset_sum_of_notMem hm
    (s := Finset.univ.erase i) (i := i) (by simp)).symm
  let a : ℝ → ℝ := fun r => min 1 ((k : ℝ)/(r+1))
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hh := hr.comp measurable_id ha
  have h1 : id ∘ Y i = fun ω => max ((Z i ω).1 - t) 0 := by
    funext ω
    simp [Y,g]
  have h2 : a ∘ (∑ j ∈ Finset.univ.erase i,Y j) =
      fun ω => admission k ((realizedQualifiers Z t η ω).erase i).card := by
    funext ω
    change a ((∑ j ∈ Finset.univ.erase i,Y j) ω) = _
    rw [Finset.sum_apply]
    have he : (∑ j ∈ Finset.univ.erase i, Y j ω) =
        ∑ j ∈ Finset.univ.erase i, qualifiesIndicator t η (Z j ω) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Y,g,(Finset.mem_erase.mp hj).1]
    rw [he,sum_indicator_erase]
    rfl
  rw [h1,h2] at hh
  exact hh

theorem measurable_rivalAdmission {Z : Fin n → Ω → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (t η : ℝ) (i : Fin n) (k : ℕ) :
    Measurable (fun ω => admission k ((realizedQualifiers Z t η ω).erase i).card) := by
  let a : ℝ → ℝ := fun r => min 1 ((k : ℝ)/(r+1))
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hsum : Measurable (fun ω => ∑ j ∈ Finset.univ.erase i, qualifiesIndicator t η (Z j ω)) :=
    Finset.measurable_sum _ (fun j _ => (measurable_qualifiesIndicator t η).comp (hZ j))
  have hprod := ha.comp hsum
  have he : a ∘ (fun ω => ∑ j ∈ Finset.univ.erase i, qualifiesIndicator t η (Z j ω)) =
      (fun ω => admission k ((realizedQualifiers Z t η ω).erase i).card) := by
    funext ω
    simp only [Function.comp_apply,sum_indicator_erase]
    rfl
  rw [he] at hprod
  exact hprod

/-- Exact factorization of the focal excess and the admission chance
of the realized competing count, the nontrivial integral step of (3). -/
theorem excess_mul_rivalAdmission_integral {Z : Fin n → Ω → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (t η : ℝ) (k : ℕ) (i : Fin n) :
    (∫ ω, max ((Z i ω).1 - t) 0 * admission k ((realizedQualifiers Z t η ω).erase i).card ∂μ) =
      (∫ ω, max ((Z i ω).1 - t) 0 ∂μ) *
      (∫ ω, admission k ((realizedQualifiers Z t η ω).erase i).card ∂μ) := by
  have hx := ((measurable_fst.comp (hZ i)).sub_const t).max
    (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
  exact (indep_excess_rival_admission hZ hi t η k i).integral_fun_mul_eq_mul_integral
    hx.aestronglyMeasurable (measurable_rivalAdmission hZ t η i k).aestronglyMeasurable

theorem qualifiers_antitone_threshold (Z : Fin n → Ω → ℝ × ℝ)
    {t u η θ : ℝ} (h : t < u) (ω : Ω) :
    realizedQualifiers Z u θ ω ⊆ realizedQualifiers Z t η ω := by
  classical
  intro i hi
  simp only [realizedQualifiers, Finset.mem_filter, Finset.mem_univ, true_and, qualifies] at hi ⊢
  exact Or.inl (h.trans_le (hi.elim le_of_lt (fun c => c.1.ge)))

theorem qualifiers_monotone_tie (Z : Fin n → Ω → ℝ × ℝ)
    (t : ℝ) {η θ : ℝ} (h : η ≤ θ) (ω : Ω) :
    realizedQualifiers Z t η ω ⊆ realizedQualifiers Z t θ ω := by
  classical
  intro i hi
  simp only [realizedQualifiers, Finset.mem_filter, Finset.mem_univ, true_and, qualifies] at hi ⊢
  exact hi.imp_right (fun c => ⟨c.1,c.2.trans h⟩)

theorem nested_finsets_same_expected_card {S T : Ω → Finset (Fin n)}
    (hS : Integrable (fun ω => ((S ω).card : ℝ)) μ)
    (hT : Integrable (fun ω => ((T ω).card : ℝ)) μ)
    (hle : ∀ ω, S ω ⊆ T ω)
    (he : (∫ ω, ((S ω).card : ℝ) ∂μ) = ∫ ω, ((T ω).card : ℝ) ∂μ) :
    S =ᵐ[μ] T := by
  have hc : (fun ω => ((S ω).card : ℝ)) ≤ᵐ[μ] (fun ω => ((T ω).card : ℝ)) :=
    Filter.Eventually.of_forall fun ω => Nat.cast_le.mpr (Finset.card_le_card (hle ω))
  filter_upwards [(integral_eq_iff_of_ae_le hS hT hc).1 he] with ω hw
  have he' : (S ω).card = (T ω).card := by exact_mod_cast hw
  exact Finset.eq_of_subset_of_card_le (hle ω) he'.ge

theorem same_expected_demand_same_qualifiers
    (Z : Fin n → Ω → ℝ × ℝ) (t u η θ : ℝ)
    (hS : Integrable (fun ω => ((realizedQualifiers Z t η ω).card : ℝ)) μ)
    (hT : Integrable (fun ω => ((realizedQualifiers Z u θ ω).card : ℝ)) μ)
    (he : (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) =
      ∫ ω, ((realizedQualifiers Z u θ ω).card : ℝ) ∂μ) :
    realizedQualifiers Z t η =ᵐ[μ] realizedQualifiers Z u θ := by
  rcases lt_trichotomy t u with h | rfl | h
  · exact (nested_finsets_same_expected_card hT hS (qualifiers_antitone_threshold Z h) he.symm).symm
  · rcases le_total η θ with h | h
    · exact nested_finsets_same_expected_card hS hT (qualifiers_monotone_tie Z t h) he
    · exact (nested_finsets_same_expected_card hT hS (qualifiers_monotone_tie Z t h) he.symm).symm
  · exact nested_finsets_same_expected_card hS hT (qualifiers_antitone_threshold Z h) he

theorem qualification_card_eq_sum {Z : Fin n → Ω → ℝ × ℝ} (t η : ℝ) (ω : Ω) :
    ((realizedQualifiers Z t η ω).card : ℝ) =
      ∑ j : Fin n, qualifiesIndicator t η (Z j ω) := by
  classical
  unfold qualifiesIndicator realizedQualifiers
  rw [← Finset.sum_filter]
  simp

theorem measurable_qualifier_count {Z : Fin n → Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (t η : ℝ) : Measurable (fun ω => ((realizedQualifiers Z t η ω).card : ℝ)) := by
  simp only [qualification_card_eq_sum]
  exact Finset.measurable_sum _ (fun j _ => (measurable_qualifiesIndicator t η).comp (hZ j))

theorem integrable_qualifier_count {Z : Fin n → Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (t η : ℝ) : Integrable (fun ω => ((realizedQualifiers Z t η ω).card : ℝ)) μ := by
  apply (integrable_const (n : ℝ)).mono'
    (measurable_qualifier_count hZ t η).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr (by simpa using Finset.card_le_univ (realizedQualifiers Z t η ω))

theorem expected_qualifier_count {Z : Fin n → Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (t η : ℝ) : (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) =
      ∑ j : Fin n, μ.real {ω | qualifies t η (Z j ω)} := by
  classical
  simp only [qualification_card_eq_sum]
  have hI (j : Fin n) : Integrable (fun ω => qualifiesIndicator t η (Z j ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      ((measurable_qualifiesIndicator t η).comp (hZ j)).aestronglyMeasurable
    filter_upwards with ω
    by_cases h : qualifies t η (Z j ω) <;> simp [qualifiesIndicator,h]
  rw [integral_finset_sum _ (fun j _ => hI j)]
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun ω => qualifiesIndicator t η (Z j ω)) =
      {ω | qualifies t η (Z j ω)}.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    simp [qualifiesIndicator,Set.indicator]
  have hm : MeasurableSet {ω | qualifies t η (Z j ω)} := hZ j (measurable_qualifies t η)
  rw [he,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

theorem integrable_rival_admission {Z : Fin n → Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i))
    (t η : ℝ) (k : ℕ) (i : Fin n) :
    Integrable (fun ω => admission k ((realizedQualifiers Z t η ω).erase i).card) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_rivalAdmission hZ t η i k).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact min_le_left _ _
  · unfold admission
    exact le_min zero_le_one (div_nonneg (by positivity) (by positivity))

theorem integrated_threshold_payoff {Z : Fin n → Ω → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z μ)
    (hx : ∀ i, Integrable (fun ω => (Z i ω).1) μ)
    (t η : ℝ) (k : ℕ) (hk : 0 < k) :
    (∫ ω, orderAverage (realizedQualifiers Z t η ω) (fun i => (Z i ω).1) k / (k : ℝ) ∂μ) =
      t * (∫ ω, utilization k (realizedQualifiers Z t η ω).card ∂μ) +
      (∑ i : Fin n, (∫ ω, max ((Z i ω).1 - t) 0 ∂μ) *
        (∫ ω, admission k ((realizedQualifiers Z t η ω).erase i).card ∂μ)) / k := by
  classical
  let q ω := realizedQualifiers Z t η ω
  let ex i ω := max ((Z i ω).1 - t) 0
  let pay i ω := admission k ((q ω).erase i).card
  have he (i : Fin n) : Integrable (ex i) μ :=
    ((hx i).sub (integrable_const t)).pos_part
  have hp (i : Fin n) : Integrable (pay i) μ := integrable_rival_admission hZ t η k i
  have hadm (i : Fin n) : Integrable (fun ω => ex i ω * pay i ω) μ := by
    have h' := (he i).bdd_mul' (c := 1) (hp i).1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg]
        · exact min_le_left _ _
        · exact le_min zero_le_one (div_nonneg (by positivity) (by positivity)))
    simpa only [mul_comm] using h'
  have hU : Integrable (fun ω => utilization k (q ω).card) μ := by
    have hm : Measurable (fun r : ℝ => min r (k : ℝ) / (k : ℝ)) := by fun_prop
    have hmq := hm.comp (measurable_qualifier_count hZ t η)
    have heq : (fun r : ℝ => min r (k : ℝ) / (k : ℝ)) ∘ (fun ω => ((q ω).card : ℝ)) =
        (fun ω => utilization k (q ω).card) := by
      funext ω
      simp [utilization,Nat.cast_min]
    rw [heq] at hmq
    apply (integrable_const (1 : ℝ)).mono' hmq.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact (div_le_one (by exact_mod_cast hk)).2 (by exact_mod_cast min_le_right (q ω).card k)
    · unfold utilization
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpw (ω : Ω) :
      orderAverage (q ω) (fun i => (Z i ω).1) k / (k : ℝ) =
        t * utilization k (q ω).card + (∑ i : Fin n, ex i ω * pay i ω) / k := by
    refine orderAverage_threshold_excess k hk (q ω) (fun i => (Z i ω).1) t ?_ ?_
    · intro i h
      have hh := (Finset.mem_filter.mp h).2
      exact hh.elim le_of_lt (fun h => h.1.ge)
    · intro i h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl h⟩
  have hEq : (∫ ω, orderAverage (q ω) (fun i => (Z i ω).1) k / (k : ℝ) ∂μ) =
      ∫ ω, t * utilization k (q ω).card + (∑ i : Fin n, ex i ω * pay i ω) / k ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hpw)
  change (∫ ω, orderAverage (q ω) (fun i => (Z i ω).1) k / (k : ℝ) ∂μ) = _
  rw [hEq, integral_add (hU.const_mul t) ((integrable_finset_sum _ (fun i _ => hadm i)).div_const _),
    integral_const_mul, integral_div, integral_finset_sum _ (fun i _ => hadm i)]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact excess_mul_rivalAdmission_integral hZ hi t η k i

/-- Realized expected demand is calibratable in the actual value/uniform model,
including the all-qualify endpoint. Zero demand is the distinct reject-all rule. -/
theorem exists_calibrated_realized {Z : Fin n → Ω → ℝ × ℝ} (hn : 0 < n)
    (hZ : ∀ i, Measurable (Z i)) (hnon : ∀ i ω, 0 ≤ (Z i ω).1)
    (hwithin : ∀ i, IndepFun (fun ω => (Z i ω).1) (fun ω => (Z i ω).2) μ)
    (huniform : ∀ (i : Fin n) (a : ℝ), a ∈ Icc 0 1 → μ.real ((fun ω => (Z i ω).2) ⁻¹' Iic a) = a)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ n) :
    ∃ t η : ℝ, 0 ≤ t ∧ η ∈ Icc 0 1 ∧
      (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) = s := by
  let ν : Fin n → Measure ℝ := fun i => μ.map (fun ω => (Z i ω).1)
  have hX (i : Fin n) : Measurable (fun ω => (Z i ω).1) :=
    measurable_fst.comp (hZ i)
  haveI (i : Fin n) : IsProbabilityMeasure (ν i) :=
    isProbabilityMeasure_map (hX i).aemeasurable
  have hnν (i : Fin n) : (ν i).real (Iio 0) = 0 := by
    have he : (fun ω => (Z i ω).1) ⁻¹' Iio 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro ω hw
      exact (not_lt_of_ge (hnon i ω)) hw
    rw [measureReal_def, show ν i = μ.map (fun ω => (Z i ω).1) from rfl,
      Measure.map_apply (hX i) measurableSet_Iio, he, measure_empty, ENNReal.toReal_zero]
  obtain ⟨t,η,ht,hη,h⟩ := market_calibration hn ν hnν hs hs'
  refine ⟨t,η,ht,hη,?_⟩
  rw [expected_qualifier_count hZ t η, ← h]
  apply Finset.sum_congr rfl
  intro i _
  have hq := qualification_mass (hX i) (measurable_snd.comp (hZ i))
    (hwithin i) t η (huniform i η hη)
  change μ.real {ω | t < (Z i ω).1 ∨ (Z i ω).1 = t ∧ (Z i ω).2 ≤ η} = _
  simp only [Function.comp_apply] at hq
  rw [hq]
  congr 1
  · simp only [ν,measureReal_def,Measure.map_apply (hX i) measurableSet_Ioi]
  · simp only [ν,measureReal_def,Measure.map_apply (hX i) (measurableSet_singleton t)]

#print axioms exists_calibrated_realized
#print axioms expected_qualifier_count
#print axioms integrated_threshold_payoff
#print axioms same_expected_demand_same_qualifiers
#print axioms indep_excess_rival_admission
#print axioms excess_mul_rivalAdmission_integral

end
end ExpectedDemand
