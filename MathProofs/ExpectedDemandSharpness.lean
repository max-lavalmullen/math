import MathProofs.ExpectedDemandLower
import MathProofs.ExpectedDemandTarget
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-! Verification of sharp markets for the expected-demand result. -/
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace ExpectedDemand
noncomputable section

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

instance unitUniform_prob : IsProbabilityMeasure unitUniform := by
  constructor
  rw [unitUniform, Measure.restrict_apply MeasurableSet.univ]
  simp [Real.volume_Icc]

theorem unitUniform_real_Iic {a : ℝ} (ha : a ∈ Icc 0 1) :
    unitUniform.real (Iic a) = a := by
  have h : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · intro h
      exact ⟨h.2.1,h.1⟩
    · intro h
      exact ⟨h.2,h.1,h.2.trans ha.2⟩
  rw [measureReal_def,unitUniform,Measure.restrict_apply measurableSet_Iic,h,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal ha.1]

abbrev SharpSpace (n : ℕ) := Fin n → ℝ × ℝ

def sharpMeasure (n : ℕ) : Measure (SharpSpace n) :=
  Measure.pi (fun _ : Fin n => unitUniform.prod unitUniform)

instance sharpMeasure_prob (n : ℕ) : IsProbabilityMeasure (sharpMeasure n) := by
  unfold sharpMeasure
  infer_instance

def sharpValues {n : ℕ} (g : Fin n → ℝ → ℝ) (i : Fin n)
    (ω : SharpSpace n) : ℝ × ℝ :=
  (g i (ω i).1,(ω i).2)

theorem sharpValues_meas {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Measurable (g i)) (i : Fin n) : Measurable (sharpValues g i) :=
  ((hg i).comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
    (measurable_snd.comp (measurable_pi_apply i))

theorem sharpValues_iIndep {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Measurable (g i)) : iIndepFun (sharpValues g) (sharpMeasure n) := by
  exact iIndepFun_pi (fun i => ((hg i).comp measurable_fst |>.prodMk measurable_snd).aemeasurable)

private theorem sharpEval_preserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (Function.eval i) (sharpMeasure n) (unitUniform.prod unitUniform) :=
  measurePreserving_eval _ _

private theorem sharpFst_preserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun ω : SharpSpace n => (ω i).1) (sharpMeasure n) unitUniform :=
  measurePreserving_fst.comp (sharpEval_preserving i)

private theorem sharpSnd_preserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun ω : SharpSpace n => (ω i).2) (sharpMeasure n) unitUniform :=
  measurePreserving_snd.comp (sharpEval_preserving i)

private theorem preimage_real_of_preserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (h : MeasurePreserving f μ ν)
    {A : Set β} (hA : MeasurableSet A) : μ.real (f ⁻¹' A) = ν.real A := by
  simp only [measureReal_def,← h.map_eq,Measure.map_apply h.measurable hA]

theorem sharpValues_uniform {n : ℕ} (g : Fin n → ℝ → ℝ) (i : Fin n) (a : ℝ)
    (ha : a ∈ Icc 0 1) :
    (sharpMeasure n).real ((fun ω => (sharpValues g i ω).2) ⁻¹' Iic a) = a :=
  (preimage_real_of_preserving (sharpSnd_preserving i) measurableSet_Iic).trans
    (unitUniform_real_Iic ha)

theorem sharpValues_indep_coin {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, Measurable (g i)) (i : Fin n) :
    IndepFun (fun ω => (sharpValues g i ω).1)
      (fun ω => (sharpValues g i ω).2) (sharpMeasure n) := by
  let f : (ℝ × ℝ) → ℝ := fun z => g i z.1
  have hfm : Measurable f := (hg i).comp measurable_fst
  have h := indepFun_prod (μ := unitUniform) (ν := unitUniform) (hg i) measurable_id
  change IndepFun (f ∘ Function.eval i) (Prod.snd ∘ Function.eval i) (sharpMeasure n)
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have he := h.measure_inter_preimage_eq_mul A B hA hB
  change (unitUniform.prod unitUniform) (f ⁻¹' A ∩ Prod.snd ⁻¹' B) =
      (unitUniform.prod unitUniform) (f ⁻¹' A) * (unitUniform.prod unitUniform) (Prod.snd ⁻¹' B) at he
  rw [← (sharpEval_preserving i).map_eq,
    Measure.map_apply (sharpEval_preserving i).measurable ((hfm hA).inter (measurable_snd hB)),
    Measure.map_apply (sharpEval_preserving i).measurable (hfm hA),
    Measure.map_apply (sharpEval_preserving i).measurable (measurable_snd hB),
    preimage_inter] at he
  exact he

theorem sharpFst_prob {n : ℕ} (i : Fin n) (a : ℝ) (ha : a ∈ Icc 0 1) :
    (sharpMeasure n).real {ω | (ω i).1 ≤ a} = a :=
  (preimage_real_of_preserving (sharpFst_preserving i) measurableSet_Iic).trans
    (unitUniform_real_Iic ha)

/-- Expected accepted value and prophet benchmark using the exact order
averaging of the stochastic model. -/
def sharpW {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Z : Fin n → Ω → ℝ × ℝ) (t η : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, orderAverage (realizedQualifiers Z t η ω) (fun i => (Z i ω).1) k / k ∂μ

def sharpH {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Z : Fin n → Ω → ℝ × ℝ) (ell : ℕ)
    (hEllN : ell ≤ Fintype.card (Fin n)) : ℝ :=
  ∫ ω, topSum (fun i => (Z i ω).1) ell hEllN / ell ∂μ

private theorem topSum_const_fin {n ell : ℕ}
    (hEllN : ell ≤ Fintype.card (Fin n)) (c : ℝ) :
    topSum (fun _ : Fin n => c) ell hEllN = (ell : ℝ) * c := by
  unfold topSum
  apply Finset.sup'_eq_of_forall
  intro S hS
  have hc := (Finset.mem_powersetCard.mp hS).2
  simp [hc,nsmul_eq_mul]

private theorem constant_qual_prob {n : ℕ} (η : ℝ) (hη : η ∈ Icc 0 1) (i : Fin n) :
    (sharpMeasure n).real {ω | qualifies 1 η (sharpValues (fun _ _ => 1) i ω)} = η := by
  simpa [qualifies,sharpValues] using sharpValues_uniform (fun _ : Fin n => fun _ => (1:ℝ)) i η hη

private theorem const_market_count_integral {n : ℕ} (η : ℝ) (hη : η ∈ Icc 0 1)
    (f : ℕ → ℝ) :
    (∫ ω, f (realizedQualifiers (sharpValues (fun _ : Fin n => fun _ => 1)) 1 η ω).card
      ∂sharpMeasure n) = bernCount (List.replicate n η) f := by
  let Z := sharpValues (fun _ : Fin n => fun _ => (1:ℝ))
  have hZ (i : Fin n) : Measurable (Z i) := sharpValues_meas (fun _ => measurable_const) _
  have hI : iIndepFun Z (sharpMeasure n) := sharpValues_iIndep (fun _ => measurable_const)
  have h := integral_boolCount_eq_bernCount
    (fun i => (measurable_qualifiesBool 1 η).comp (hZ i))
    (hI.comp (fun _ => qualifiesBool 1 η) (fun _ => measurable_qualifiesBool 1 η)) f
  have hparams :
      (List.ofFn fun i : Fin n =>
        (sharpMeasure n).real ((qualifiesBool 1 η ∘ Z i) ⁻¹' {true})) = List.replicate n η := by
    have he (i : Fin n) :
        (sharpMeasure n).real ((qualifiesBool 1 η ∘ Z i) ⁻¹' {true}) = η :=
      (qualBool_prob 1 η).trans (constant_qual_prob η hη i)
    simp_rw [he]
    simp
  rw [hparams] at h
  simpa only [Function.comp_apply,qualBool_count] using h

/-- The constant-one branch is attained exactly, including both endpoint
targets, with genuinely independent uniform tie coins. -/
theorem constant_market_exact {n : ℕ} (hn : 0 < n) (k ell : ℕ)
    (hk : 0 < k) (hEll : 0 < ell) (hEllN : ell ≤ Fintype.card (Fin n))
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ n) :
    let Z := sharpValues (fun _ : Fin n => fun _ => (1:ℝ))
    let η := s / n
    η ∈ Icc 0 1 ∧
      (∫ ω, ((realizedQualifiers Z 1 η ω).card : ℝ) ∂sharpMeasure n) = s ∧
      sharpH (sharpMeasure n) Z ell hEllN = 1 ∧
      sharpW (sharpMeasure n) Z 1 η k = utilizationFloor n k s := by
  dsimp only
  let Z := sharpValues (fun _ : Fin n => fun _ => (1:ℝ))
  let η := s / n
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hη : η ∈ Icc 0 1 := ⟨div_nonneg hs₀ hn'.le,(div_le_one hn').2 hs₁⟩
  have hZ (i : Fin n) : Measurable (Z i) := sharpValues_meas (fun _ => measurable_const) _
  have hI : iIndepFun Z (sharpMeasure n) := sharpValues_iIndep (fun _ => measurable_const)
  have hXi (i : Fin n) : Integrable (fun ω => (Z i ω).1) (sharpMeasure n) := integrable_const 1
  refine ⟨hη,?_,?_,?_⟩
  · change (∫ ω, ((realizedQualifiers Z 1 η ω).card : ℝ) ∂sharpMeasure n) = s
    rw [expected_qualifier_count hZ]
    calc
      _ = ∑ _ : Fin n, η := Finset.sum_congr rfl (fun i _ => constant_qual_prob η hη i)
      _ = s := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,η]
        field_simp
  · unfold sharpH
    simp [sharpValues,topSum_const_fin,Nat.cast_ne_zero.mpr hEll.ne']
  · unfold sharpW utilizationFloor
    rw [integrated_threshold_payoff hZ hI hXi 1 η k hk]
    simp only [Z,sharpValues,sub_self,max_self,integral_zero,zero_mul,Finset.sum_const_zero,
      zero_div,add_zero,one_mul]
    exact const_market_count_integral η hη (utilization k)

private theorem sharpFst_event_meas {n : ℕ} (i : Fin n) (q : ℝ) :
    MeasurableSet {ω : SharpSpace n | (ω i).1 ≤ q} :=
  (sharpFst_preserving i).measurable measurableSet_Iic

/-- Two-point values, realized from independent uniforms distinct from tie uniforms. -/
def jumpMap {n : ℕ} (p a : Fin n → ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  if u ≤ p i then a i else 0

def jumpValues {n : ℕ} (p a : Fin n → ℝ) := sharpValues (jumpMap p a)

theorem jumpMap_meas {n : ℕ} (p a : Fin n → ℝ) (i : Fin n) :
    Measurable (jumpMap p a i) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem jumpValues_integrable {n : ℕ} (p a : Fin n → ℝ) (i : Fin n) :
    Integrable (fun ω => (jumpValues p a i ω).1) (sharpMeasure n) := by
  change Integrable (fun ω : SharpSpace n => if (ω i).1 ≤ p i then a i else 0) _
  exact (integrable_const (a i)).indicator (sharpFst_event_meas i (p i))

theorem jumpValues_nonnegative {n : ℕ} (p a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ω : SharpSpace n) (i : Fin n) : 0 ≤ (jumpValues p a i ω).1 := by
  change 0 ≤ if (ω i).1 ≤ p i then a i else 0
  split_ifs
  · exact ha i
  · exact le_rfl

theorem jump_qualifies {n : ℕ} (p a : Fin n → ℝ) (ha : ∀ i, 1 < a i)
    (η : ℝ) (ω : SharpSpace n) (i : Fin n) :
    qualifies 1 η (jumpValues p a i ω) ↔ (ω i).1 ≤ p i := by
  by_cases h : (ω i).1 ≤ p i
  · simp [qualifies,jumpValues,sharpValues,jumpMap,h,ha i]
  · simp [qualifies,jumpValues,sharpValues,jumpMap,h]

theorem jump_qual_prob {n : ℕ} (p a : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc 0 1)
    (ha : ∀ i, 1 < a i) (η : ℝ) (i : Fin n) :
    (sharpMeasure n).real {ω | qualifies 1 η (jumpValues p a i ω)} = p i := by
  have he : {ω | qualifies 1 η (jumpValues p a i ω)} =
      {ω : SharpSpace n | (ω i).1 ≤ p i} := by
    ext ω
    exact jump_qualifies p a ha η ω i
  rw [he]
  exact sharpFst_prob i _ (hp i)

theorem jump_expected_qualifiers {n : ℕ} (p a : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc 0 1)
    (ha : ∀ i, 1 < a i) (η : ℝ) :
    (∫ ω, ((realizedQualifiers (jumpValues p a) 1 η ω).card : ℝ) ∂sharpMeasure n) = ∑ i, p i := by
  have hZ : ∀ i, Measurable (jumpValues p a i) := sharpValues_meas (jumpMap_meas p a)
  rw [expected_qualifier_count hZ]
  apply Finset.sum_congr rfl
  exact fun i _ => jump_qual_prob p a hp ha η i

theorem jump_excess_integral {n : ℕ} (p a : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc 0 1)
    (ha : ∀ i, 1 < a i) (i : Fin n) :
    (∫ ω, max ((jumpValues p a i ω).1 - 1) 0 ∂sharpMeasure n) = p i * (a i - 1) := by
  have h : (fun ω => max ((jumpValues p a i ω).1 - 1) 0) =
      {ω : SharpSpace n | (ω i).1 ≤ p i}.indicator (fun _ => a i - 1) := by
    funext ω
    by_cases hω : (ω i).1 ≤ p i
    · simp [jumpValues,sharpValues,jumpMap,hω,indicator, max_eq_left (sub_nonneg.mpr (ha i).le)]
    · simp [jumpValues,sharpValues,jumpMap,hω,indicator]
  rw [h,integral_indicator (sharpFst_event_meas i (p i)),
    setIntegral_const,smul_eq_mul,sharpFst_prob i _ (hp i)]

theorem jump_value_integral {n : ℕ} (p a : Fin n → ℝ) (hp : ∀ i, p i ∈ Icc 0 1)
    (i : Fin n) :
    (∫ ω, (jumpValues p a i ω).1 ∂sharpMeasure n) = p i * a i := by
  change (∫ ω, {ω : SharpSpace n | (ω i).1 ≤ p i}.indicator (fun _ => a i) ω
    ∂sharpMeasure n) = _
  rw [integral_indicator (sharpFst_event_meas i (p i)),
    setIntegral_const,smul_eq_mul,sharpFst_prob i _ (hp i)]

private theorem rival_count_at_zero {m : ℕ} (Z : Fin (m+1) → SharpSpace (m+1) → ℝ × ℝ)
    (η : ℝ) (ω : SharpSpace (m+1)) :
    boolCount (fun j : Fin m => qualifiesBool 1 η (Z j.succ ω)) =
      ((realizedQualifiers Z 1 η ω).erase 0).card := by
  classical
  have hfull := qualBool_count Z 1 η ω
  unfold boolCount at hfull ⊢
  rw [Fin.sum_univ_succ] at hfull
  by_cases h : qualifies 1 η (Z 0 ω)
  · have hm : 0 ∈ realizedQualifiers Z 1 η ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hcard := Finset.card_erase_add_one hm
    have hb : bitN (qualifiesBool 1 η (Z 0 ω)) = 1 := by simp [qualifiesBool,h,bitN]
    rw [hb] at hfull
    apply Nat.add_left_cancel (n := 1)
    exact hfull.trans (by simpa [Nat.add_comm] using hcard.symm)
  · have hm : 0 ∉ realizedQualifiers Z 1 η ω := by simpa [realizedQualifiers] using h
    have hb : bitN (qualifiesBool 1 η (Z 0 ω)) = 0 := by simp [qualifiesBool,h,bitN]
    rw [hb,zero_add] at hfull
    rwa [Finset.erase_eq_of_notMem hm]

theorem jump_rival_admission {m : ℕ} (p a : Fin (m+1) → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (ha : ∀ i, 1 < a i) (η : ℝ) (k : ℕ) :
    (∫ ω, admission k ((realizedQualifiers (jumpValues p a) 1 η ω).erase 0).card
      ∂sharpMeasure (m+1)) = bernCount (List.ofFn fun j : Fin m => p j.succ) (admission k) := by
  let Z := jumpValues p a
  have hZ := sharpValues_meas (jumpMap_meas p a)
  have hI := sharpValues_iIndep (jumpMap_meas p a)
  let B : Fin m → SharpSpace (m+1) → Bool := fun j => qualifiesBool 1 η ∘ Z j.succ
  have hB (j : Fin m) : Measurable (B j) := (measurable_qualifiesBool 1 η).comp (hZ j.succ)
  have hInd : iIndepFun B (sharpMeasure (m+1)) :=
    (hI.precomp (Fin.succ_injective m)).comp (fun _ => qualifiesBool 1 η)
      (fun _ => measurable_qualifiesBool 1 η)
  have h := integral_boolCount_eq_bernCount hB hInd (admission k)
  have hprob (j : Fin m) : (sharpMeasure (m+1)).real (B j ⁻¹' {true}) = p j.succ :=
    (qualBool_prob 1 η).trans (jump_qual_prob p a hp ha η j.succ)
  have he : (List.ofFn (fun j : Fin m => (sharpMeasure (m+1)).real (B j ⁻¹' {true}))) =
      List.ofFn (fun j : Fin m => p j.succ) := congrArg List.ofFn (funext hprob)
  rw [he] at h
  simpa only [B,Function.comp_apply,rival_count_at_zero] using h

/-- The top ell sum contains at least any given nonnegative coordinate. -/
theorem topSum_ge_coordinate {n ell : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hEllN : ell ≤ Fintype.card (Fin n)) (hEll : 0 < ell) (i : Fin n) :
    x i ≤ topSum x ell hEllN := by
  classical
  let U : Finset (Fin n) := Finset.univ.erase i
  have hc : U.card + 1 = Fintype.card (Fin n) := by
    exact (Finset.card_erase_add_one (Finset.mem_univ i)).trans Finset.card_univ
  have hle : ell - 1 ≤ U.card := by omega
  obtain ⟨R,hsub,hcr⟩ := Finset.exists_subset_card_eq hle
  have hir : i ∉ R := fun hm => Finset.notMem_erase _ _ (hsub hm)
  have hs : insert i R ∈ Finset.univ.powersetCard ell := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _,?_⟩
    rw [Finset.card_insert_of_notMem hir,hcr]
    omega
  unfold topSum
  calc
    x i ≤ ∑ j ∈ insert i R, x j := by
      rw [Finset.sum_insert hir]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hx j)
    _ ≤ _ := Finset.le_sup' (fun T : Finset (Fin n) => ∑ j ∈ T, x j) hs

theorem integrable_sharpH_integrand {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n ell : ℕ} (Z : Fin n → Ω → ℝ × ℝ)
    (hZ : ∀ i, Measurable (Z i)) (hXi : ∀ i, Integrable (fun ω => (Z i ω).1) μ)
    (hXn : ∀ ω i, 0 ≤ (Z i ω).1)
    (hEllN : ell ≤ Fintype.card (Fin n)) (hEll : 0 < ell) :
    Integrable (fun ω => topSum (fun i => (Z i ω).1) ell hEllN / ell) μ := by
  let X : Fin n → Ω → ℝ := fun i ω => (Z i ω).1
  let top : Ω → ℝ := fun ω => topSum (fun i => X i ω) ell hEllN / ell
  have htopm : Measurable top := by
    dsimp only [top]
    apply Measurable.div_const
    unfold topSum
    have hs := Finset.measurable_sup'
      (Finset.powersetCard_nonempty.mpr (by simpa using hEllN) :
        (Finset.univ.powersetCard ell : Finset (Finset (Fin n))).Nonempty)
      (f := fun S => fun ω => ∑ i ∈ S, X i ω)
      (fun S _ => Finset.measurable_sum _ (fun i _ => measurable_fst.comp (hZ i)))
    convert hs using 1
    ext ω
    rw [Finset.sup'_apply]
  have hsum : Integrable (fun ω => (∑ i, X i ω) / ell) μ :=
    (integrable_finset_sum Finset.univ (fun i _ => hXi i)).div_const _
  refine hsum.mono htopm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hn : n ≠ 0 := by
    simp only [Fintype.card_fin] at hEllN
    omega
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
  have htopn : 0 ≤ top ω := by
    dsimp only [top]
    exact div_nonneg ((hXn ω i).trans (topSum_ge_coordinate _ (hXn ω) hEllN hEll i))
      (Nat.cast_nonneg _)
  have hcap := topAverage_threshold_excess (fun i => X i ω) ell hEllN hEll 0
  have hcap' : top ω ≤ (∑ i, X i ω) / ell := by
    have hmax (j : Fin n) : max (X j ω - 0) 0 = X j ω := by simpa using max_eq_left (hXn ω j)
    simp only [hmax,zero_add] at hcap
    exact hcap
  change ‖top ω‖ ≤ ‖_‖
  rw [Real.norm_of_nonneg htopn,Real.norm_of_nonneg (htopn.trans hcap')]
  exact hcap'

theorem jump_prophet_lower_bound {n ell : ℕ} (p a : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (ha : ∀ i, 1 < a i)
    (hEllN : ell ≤ Fintype.card (Fin n)) (hEll : 0 < ell) (i : Fin n) :
    p i * a i / ell ≤ sharpH (sharpMeasure n) (jumpValues p a) ell hEllN := by
  have hn := jumpValues_nonnegative p a (fun j => (zero_lt_one.trans (ha j)).le)
  have hi := jumpValues_integrable p a
  have htop := integrable_sharpH_integrand (jumpValues p a) (sharpValues_meas (jumpMap_meas p a))
    hi hn hEllN hEll
  have hle := integral_mono_ae ((hi i).div_const (ell : ℝ)) htop
    (ae_of_all _ fun ω => div_le_div_of_nonneg_right
      (topSum_ge_coordinate _ (hn ω) hEllN hEll i) (Nat.cast_nonneg ell))
  rw [integral_div,jump_value_integral p a hp i] at hle
  exact hle

theorem orderAverage_nonnegative {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (k : ℕ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ orderAverage S x k / k := by
  rw [orderAverage_eq]
  exact div_nonneg (mul_nonneg (le_min zero_le_one
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (Finset.sum_nonneg fun i _ => hx i))
    (Nat.cast_nonneg _)

theorem orderAverage_le_ordinaryCap {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (k : ℕ) (hk : 0 < k) (i : Fin n) (hx : ∀ j, 0 ≤ x j)
    (hOrd : ∀ j ≠ i, x j ≤ 2) (hZero : i ∉ S → x i = 0) :
    orderAverage S x k / k ≤ 2 + x i * admission k (S.erase i).card / k := by
  classical
  let A : ℝ := min 1 ((k : ℝ)/S.card)
  have hAn : 0 ≤ A := le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hpro : A * (S.card : ℝ) ≤ k := by
    by_cases hS : S.card = 0
    · simp [hS]
    · calc
        _ ≤ ((k : ℝ)/S.card) * S.card := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        _ = _ := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hS)
  have hterm : A * x i = x i * admission k (S.erase i).card := by
    by_cases hm : i ∈ S
    · have hc : ((S.erase i).card : ℝ) + 1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hm
      unfold A admission
      rw [hc,mul_comm]
    · simp [hZero hm]
  have hsum : (∑ j ∈ S, x j) ≤ (S.card : ℝ) * 2 + x i := by
    calc
      _ ≤ ∑ j ∈ S, (2 + if j = i then x i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = i
        · subst j
          simp
        · simp [hj,hOrd j hj]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_ite_eq']
        by_cases hm : i ∈ S <;> simp [hm,hx i]
  rw [orderAverage_eq,Finset.sum_coe_sort S x]
  change A * _ / _ ≤ _
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc
    _ ≤ A * ((S.card : ℝ) * 2 + x i) / k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hAn) hk'.le
    _ ≤ _ := by
      rw [mul_add,← mul_assoc,hterm,add_div]
      have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpro (by norm_num : (0:ℝ) ≤ 2)) hk'.le
      have he : (k : ℝ) * 2 / k = 2 := by field_simp
      rw [he] at h
      linarith

theorem jump_payoff_upper_bound {m k : ℕ} (p a : Fin (m+1) → ℝ)
    (hp : ∀ i, p i ∈ Icc 0 1) (ha : ∀ i, 1 < a i)
    (hOrd : ∀ i ≠ 0, a i ≤ 2) (hk : 0 < k) (η : ℝ) :
    sharpW (sharpMeasure (m+1)) (jumpValues p a) 1 η k ≤
      2 + p 0 * a 0 * bernCount (List.ofFn (fun j : Fin m => p j.succ)) (admission k) / k := by
  classical
  let Z := jumpValues p a
  let X (i : Fin (m+1)) (ω : SharpSpace (m+1)) := (Z i ω).1
  let S ω := realizedQualifiers Z 1 η ω
  let pay ω := admission k ((S ω).erase 0).card
  let ex ω := max (X 0 ω - 1) 0
  let cap ω := 2 + X 0 ω * pay ω / k
  have hZ : ∀ i, Measurable (Z i) := sharpValues_meas (jumpMap_meas p a)
  have hI : iIndepFun Z (sharpMeasure (m+1)) := sharpValues_iIndep (jumpMap_meas p a)
  have hX := jumpValues_nonnegative p a (fun j => (zero_lt_one.trans (ha j)).le)
  have hIntX := jumpValues_integrable p a
  have hIntPay : Integrable pay (sharpMeasure (m+1)) :=
    integrable_rival_admission hZ 1 η k 0
  have hIntProd : Integrable (fun ω => X 0 ω * pay ω) (sharpMeasure (m+1)) := by
    have h := (hIntX 0).bdd_mul' (c := 1) hIntPay.1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg]
        · exact min_le_left _ _
        · exact le_min zero_le_one (div_nonneg (by positivity) (by positivity)))
    simpa only [mul_comm] using h
  have hInt : Integrable cap (sharpMeasure (m+1)) :=
    (integrable_const 2).add (hIntProd.div_const _)
  have hPoint (ω : SharpSpace (m+1)) : orderAverage (S ω) (fun j => X j ω) k / k ≤ cap ω := by
    apply orderAverage_le_ordinaryCap _ _ k hk 0 (hX ω)
    · intro j hj
      change (if (ω j).1 ≤ p j then a j else 0) ≤ 2
      split_ifs
      · exact hOrd j hj
      · norm_num
    · intro hm
      change (if (ω 0).1 ≤ p 0 then a 0 else 0) = 0
      have hn : ¬ (ω 0).1 ≤ p 0 := by
        intro hh
        exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (jump_qualifies p a ha η ω 0).2 hh⟩)
      rw [if_neg hn]
  have hEq (ω : SharpSpace (m+1)) : X 0 ω = (a 0 / (a 0 - 1)) * ex ω := by
    change (if (ω 0).1 ≤ p 0 then a 0 else 0) =
      (a 0 / (a 0 - 1)) * max ((if (ω 0).1 ≤ p 0 then a 0 else 0) - 1) 0
    by_cases he : (ω 0).1 ≤ p 0
    · simp only [he,if_true,max_eq_left (sub_nonneg.mpr (ha 0).le)]
      field_simp [ne_of_gt (sub_pos.mpr (ha 0))]
    · simp [he]
  have hprod : (∫ ω, X 0 ω * pay ω ∂sharpMeasure (m+1)) =
      p 0 * a 0 * bernCount (List.ofFn (fun j : Fin m => p j.succ)) (admission k) := by
    have hc : (fun ω => X 0 ω * pay ω) = fun ω =>
        (a 0 / (a 0 - 1)) * (ex ω * pay ω) := by
      funext ω
      rw [hEq ω,mul_assoc]
    rw [hc,integral_const_mul]
    have hx := excess_mul_rivalAdmission_integral hZ hI 1 η k (0 : Fin (m+1))
    change (∫ ω, ex ω * pay ω ∂sharpMeasure (m+1)) =
      (∫ ω, ex ω ∂sharpMeasure (m+1)) * (∫ ω, pay ω ∂sharpMeasure (m+1)) at hx
    rw [hx]
    have hex : (∫ ω, ex ω ∂sharpMeasure (m+1)) = p 0 * (a 0 - 1) :=
      jump_excess_integral p a hp ha 0
    have hpay : (∫ ω, pay ω ∂sharpMeasure (m+1)) =
        bernCount (List.ofFn (fun j : Fin m => p j.succ)) (admission k) :=
      jump_rival_admission p a hp ha η k
    rw [hex,hpay]
    field_simp [ne_of_gt (sub_pos.mpr (ha 0))]
    ring
  have hle := integral_mono_of_nonneg
    (ae_of_all _ (fun ω => orderAverage_nonnegative (S ω) (fun j => X j ω) k (hX ω))) hInt
    (ae_of_all _ hPoint)
  change sharpW (sharpMeasure (m+1)) Z 1 η k ≤ ∫ ω, cap ω ∂sharpMeasure (m+1) at hle
  dsimp only [cap] at hle
  rw [integral_add (integrable_const 2) (hIntProd.div_const _),integral_const,integral_div,hprod] at hle
  simpa using hle

def spikeParams {m : ℕ} (ε : ℝ) (r : Fin m → ℝ) : Fin (m+1) → ℝ :=
  Fin.cases ε r

def spikeAmplitudes (m : ℕ) (M : ℝ) : Fin (m+1) → ℝ :=
  Fin.cases M (fun _ => 2)

def spikeMarket {m : ℕ} (ε : ℝ) (r : Fin m → ℝ) (M : ℝ) :=
  jumpValues (spikeParams ε r) (spikeAmplitudes m M)

/-- Fix the probability of the exceptional applicant and the ordinary
qualification probabilities. The actual random-order market approaches
its admission-only ratio as the exceptional value increases. -/
theorem spike_market_arbitrarily_close {m k ell : ℕ} (hk : 0 < k) (hEll : 0 < ell)
    (hEllN : ell ≤ Fintype.card (Fin (m+1))) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (r : Fin m → ℝ) (hr : ∀ i, r i ∈ Icc 0 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℝ, 2 < M ∧
      let Z := spikeMarket ε r M
      let μ := sharpMeasure (m+1)
      (∫ ω, ((realizedQualifiers Z 1 0 ω).card : ℝ) ∂μ) = ε + ∑ j, r j ∧
      0 < sharpH μ Z ell hEllN ∧
      sharpW μ Z 1 0 k / sharpH μ Z ell hEllN <
        (ell : ℝ)/k * bernCount (List.ofFn r) (admission k) + δ := by
  let A := bernCount (List.ofFn r) (admission k)
  have hA : 0 ≤ A := by
    apply bernCount_nonneg (admission k)
    · intro j
      unfold admission
      exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (by positivity))
    · intro x hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact hr j
  obtain ⟨M,hM,hnear⟩ := spike_ratio_of_remainder ε A k ell δ hε hA
    (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hEll) hδ
  let p := spikeParams ε r
  let a := spikeAmplitudes m M
  have hp : ∀ i, p i ∈ Icc 0 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hε.le,hε₁⟩
    · exact hr j
  have ha : ∀ i, 1 < a i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (by norm_num : (1 : ℝ) < 2).trans hM
    · norm_num [a,spikeAmplitudes]
  have hOrd : ∀ i ≠ (0:Fin (m+1)), a i ≤ 2 := by
    intro i
    refine Fin.cases (by simp) (fun j _ => by simp [a,spikeAmplitudes]) i
  have hH := jump_prophet_lower_bound p a hp ha hEllN hEll 0
  have hW := jump_payoff_upper_bound p a hp ha hOrd hk 0
  have hH' : ε * M / ell ≤ sharpH (sharpMeasure (m+1)) (spikeMarket ε r M) ell hEllN := hH
  have hW' : sharpW (sharpMeasure (m+1)) (spikeMarket ε r M) 1 0 k ≤
      2 + ε * M * A / k := hW
  refine ⟨M,hM,?_,
    (div_pos (mul_pos hε (by linarith)) (Nat.cast_pos.mpr hEll)).trans_le hH',
    hnear _ _ hH' hW'⟩
  rw [show spikeMarket ε r M = jumpValues p a from rfl,
    jump_expected_qualifiers p a hp ha 0, Fin.sum_univ_succ]
  rfl

/-- Choose both the exceptional probability and exceptional magnitude to
approximate the exact admission branch at every strictly positive target. -/
theorem admission_branch_sharp {m k ell : ℕ} (hk : 0 < k) (hEll : 0 < ell)
    (hEllN : ell ≤ Fintype.card (Fin (m+1))) (s : ℝ) (hs : 0 < s) (hsN : s ≤ (m:ℝ)+1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, ∃ r : Fin m → ℝ, ∃ M : ℝ, 2 < M ∧
      let Z := spikeMarket ε r M
      let μ := sharpMeasure (m+1)
      (∫ ω, ((realizedQualifiers Z 1 0 ω).card : ℝ) ∂μ) = s ∧
      0 < sharpH μ Z ell hEllN ∧
      sharpW μ Z 1 0 k / sharpH μ Z ell hEllN <
        (ell : ℝ)/k * admissionFloor m k (min s m) + δ := by
  by_cases hsM : s ≤ m
  · let c : ℝ := (ell : ℝ)/k
    have hc : 0 < c := div_pos (Nat.cast_pos.mpr hEll) (Nat.cast_pos.mpr hk)
    have hδ' : 0 < δ/(2*c) := div_pos hδ (mul_pos (by norm_num) hc)
    obtain ⟨L,hL⟩ := exists_minimizer m s (admission k) (exists_feasible m s hs.le hsM)
    let r : Fin m → ℝ := fun i => L[i.val]'(by rw [hL.1.1]; exact i.isLt)
    have hList : List.ofFn r = L := by
      have hh := hL.1.1
      subst m
      exact List.ofFn_getElem L
    have hr (i : Fin m) : r i ∈ Icc 0 1 := by
      apply hL.1.2.2
      exact List.getElem_mem _
    have hrSum : (∑ j,r j) = s := by rw [← List.sum_ofFn,hList,hL.1.2.1]
    obtain ⟨ε,hε,hεb,hprox⟩ := choose_small_spike m k r s (δ/(2*c)) hs hδ'
    let r' : Fin m → ℝ := fun j => (1-ε/s)*r j
    have hα : 0 ≤ 1-ε/s := by
      apply sub_nonneg.mpr
      exact (div_le_one hs).2 (hεb.le.trans (min_le_right _ _))
    have hr' (i : Fin m) : r' i ∈ Icc 0 1 :=
      ⟨mul_nonneg hα (hr i).1,
        (mul_le_of_le_one_left (hr i).1 (sub_le_self _ (div_nonneg hε.le hs.le))).trans (hr i).2⟩
    obtain ⟨M,hM,hmean,hH,hW⟩ := spike_market_arbitrarily_close hk hEll hEllN ε hε
      (hεb.le.trans (min_le_left _ _)) r' hr' (δ/2) (by positivity)
    have hs' : ε + (∑ j, r' j) = s := by
      dsimp only [r']
      rw [← Finset.mul_sum,hrSum]
      field_simp [hs.ne']
    rw [hs'] at hmean
    have he := admissionFloor_eq_at_min hL
    rw [hList,← he] at hprox
    have hchange : c * (δ / (2*c)) = δ/2 := by field_simp; ring
    refine ⟨ε,r',M,hM,hmean,hH,hW.trans ?_⟩
    rw [min_eq_left hsM]
    change c*bernCount (List.ofFn r') (admission k) + δ/2 < c*admissionFloor m k s + δ
    have hh := mul_lt_mul_of_pos_left hprox hc
    rw [mul_add,hchange] at hh
    linarith
  · have hm : (m : ℝ) < s := lt_of_not_ge hsM
    let ε : ℝ := s - m
    let r : Fin m → ℝ := fun _ => 1
    have hε : 0 < ε := sub_pos.mpr hm
    have hε₁ : ε ≤ 1 := by dsimp [ε]; linarith
    have hr (i : Fin m) : r i ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    obtain ⟨M,hM,hmn,hH,hW⟩ := spike_market_arbitrarily_close hk hEll hEllN ε hε hε₁ r hr δ hδ
    have hev : ε + ∑ j, r j = s := by simp [ε,r,nsmul_eq_mul]
    rw [hev] at hmn
    have hL : bernCount (List.ofFn r) (admission k) = admissionFloor m k m := by
      have hones := bernCount_append_ones m [] (admission k)
      simpa [r,admissionFloor_top] using hones
    rw [hL,← min_eq_right hm.le] at hW
    exact ⟨ε,r,M,hM,hmn,hH,hW⟩

/-- Admissibility of an actual threshold-policy market. Both the value and
its tie coin are independent within applicant, and the full pairs are
independent across applicants. -/
def IsCalibratedMarket {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Z : Fin n → Ω → ℝ × ℝ) (t η s : ℝ) : Prop :=
  (∀ i, Measurable (Z i)) ∧
  iIndepFun Z μ ∧
  (∀ i, IndepFun (fun ω => (Z i ω).1) (fun ω => (Z i ω).2) μ) ∧
  (∀ (i : Fin n) (a : ℝ), a ∈ Icc 0 1 → μ.real ((fun ω => (Z i ω).2) ⁻¹' Iic a) = a) ∧
  (∀ i, Integrable (fun ω => (Z i ω).1) μ) ∧
  (∀ ω i, 0 ≤ (Z i ω).1) ∧
  0 ≤ t ∧ η ∈ Icc 0 1 ∧
  (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) = s

/-- All calibrated ratios with strictly positive prophet denominator. The
sample space is quantified rather than fixed to the spaces used by the
sharpness constructions. The arrival-order expectation is already taken
over the independent uniform permutation in sharpW. -/
def calibratedRatioSet (m k ell : ℕ) (hEllN : ell ≤ Fintype.card (Fin (m+1)))
    (s : ℝ) : Set ℝ :=
  { v | ∃ (Ω : Type) (mΩ : MeasurableSpace Ω)
      (μ : @Measure Ω mΩ) (_ : IsProbabilityMeasure μ)
      (Z : Fin (m+1) → Ω → ℝ × ℝ) (t η : ℝ),
      @IsCalibratedMarket Ω mΩ _ μ Z t η s ∧
      0 < @sharpH Ω mΩ _ μ Z ell hEllN ∧
      v = @sharpW Ω mΩ _ μ Z t η k / @sharpH Ω mΩ _ μ Z ell hEllN }

theorem constant_branch_mem_ratioSet {m k ell : ℕ} (hk : 0 < k) (hEll : 0 < ell)
    (hEllN : ell ≤ Fintype.card (Fin (m+1))) (s : ℝ) (hs₀ : 0 ≤ s) (hsN : s ≤ (m:ℝ)+1) :
    utilizationFloor (m+1) k s ∈ calibratedRatioSet m k ell hEllN s := by
  let g : Fin (m+1) → ℝ → ℝ := fun _ _ => 1
  let Z := sharpValues g
  let μ := sharpMeasure (m+1)
  let η : ℝ := s/(m+1 : ℕ)
  obtain ⟨hη,hs,hH,hW⟩ := constant_market_exact (Nat.succ_pos m) k ell hk hEll hEllN s hs₀
    (by push_cast; exact hsN)
  have hCal : IsCalibratedMarket μ Z 1 η s := by
    have hg : ∀ i, Measurable (g i) := fun _ => measurable_const
    exact ⟨sharpValues_meas hg,sharpValues_iIndep hg,sharpValues_indep_coin hg,
      sharpValues_uniform g,fun _ => integrable_const 1,fun _ _ => zero_le_one,
      zero_le_one,hη,hs⟩
  have hHp : 0 < sharpH μ Z ell hEllN := by
    change 0 < sharpH μ Z ell hEllN
    exact hH.symm ▸ zero_lt_one
  have hv : utilizationFloor (m+1) k s = sharpW μ Z 1 η k / sharpH μ Z ell hEllN := by
    rw [show sharpH μ Z ell hEllN = 1 from hH,
      show sharpW μ Z 1 η k = utilizationFloor (m+1) k s from hW,div_one]
  exact ⟨SharpSpace (m+1),inferInstance,μ,inferInstance,Z,1,η,hCal,hHp,hv⟩

theorem admission_branch_near_mem_ratioSet {m k ell : ℕ} (hk : 0 < k) (hEll : 0 < ell)
    (hEllN : ell ≤ Fintype.card (Fin (m+1))) (s : ℝ) (hs : 0 < s) (hsN : s ≤ (m:ℝ)+1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ratio ∈ calibratedRatioSet m k ell hEllN s,
      ratio < (ell : ℝ)/k * admissionFloor m k (min s m) + δ := by
  obtain ⟨ε,r,M,hM,hmean,hH,hW⟩ := admission_branch_sharp hk hEll hEllN s hs hsN δ hδ
  let Z := spikeMarket ε r M
  let μ := sharpMeasure (m+1)
  have ha (i : Fin (m+1)) : 0 ≤ spikeAmplitudes m M i := by
    refine Fin.cases (by change 0 ≤ M; linarith) (fun j => ?_) i
    norm_num [spikeAmplitudes]
  have hCal : IsCalibratedMarket μ Z 1 0 s := by
    let p := spikeParams ε r
    let a := spikeAmplitudes m M
    have hg := jumpMap_meas p a
    exact ⟨sharpValues_meas hg,sharpValues_iIndep hg,sharpValues_indep_coin hg,
      sharpValues_uniform (jumpMap p a), jumpValues_integrable p a,
      jumpValues_nonnegative p a ha,zero_le_one,⟨le_rfl,zero_le_one⟩,hmean⟩
  exact ⟨sharpW μ Z 1 0 k / sharpH μ Z ell hEllN,
    ⟨SharpSpace (m+1),inferInstance,μ,inferInstance,Z,1,0,hCal,hH,rfl⟩,hW⟩

/-- A calibrated rule with zero expected demand accepts nothing almost
surely, even when a finite threshold happens to suffice. The separate
reject-all rule agrees with its payoff. -/
theorem zero_demand_payoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Fin n → Ω → ℝ × ℝ}
    (hZ : ∀ i, Measurable (Z i)) (t η : ℝ) (k : ℕ)
    (hs : (∫ ω, ((realizedQualifiers Z t η ω).card : ℝ) ∂μ) = 0) :
    sharpW μ Z t η k = 0 := by
  have h := nested_finsets_same_expected_card (μ := μ)
    (S := fun _ : Ω => (∅ : Finset (Fin n))) (T := realizedQualifiers Z t η)
    (by simp)
    (integrable_qualifier_count hZ t η)
    (fun _ => Finset.empty_subset _) (by simp [hs])
  unfold sharpW
  apply integral_eq_zero_of_ae
  filter_upwards [h] with ω hω
  rw [← hω,orderAverage_eq]
  simp

/-- Main result of Exact Finite-Market Guarantees for Expected-Demand
Thresholds: the exact worst-case ratio of the actual calibrated uniform
random-order policy, at every feasible expected demand and positive k, ell. -/
theorem exact_expected_demand_ratio (m k ell : ℕ) (hk : 0 < k) (hEll : 0 < ell)
    (hEllN : ell ≤ Fintype.card (Fin (m+1))) (s : ℝ) (hs₀ : 0 ≤ s) (hsN : s ≤ (m:ℝ)+1) :
    sInf (calibratedRatioSet m k ell hEllN s) =
      min (utilizationFloor (m+1) k s) ((ell : ℝ)/k * admissionFloor m k (min s m)) := by
  let R := calibratedRatioSet m k ell hEllN s
  let U := utilizationFloor (m+1) k s
  let L := (ell : ℝ)/k * admissionFloor m k (min s m)
  have hU : U ∈ R := constant_branch_mem_ratioSet hk hEll hEllN s hs₀ hsN
  have hLower : ∀ v ∈ R, min U L ≤ v := by
    intro v hv
    obtain ⟨Ω,mΩ,μ,hprob,Z,t,η,hcal,hH,hv⟩ := hv
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hprob
    obtain ⟨hZ,hI,_,_,hXi,hXn,ht,_,hs⟩ := hcal
    rw [hv]
    apply (le_div_iff₀ hH).2
    exact finite_threshold_lower_bound hZ hI hXi hXn ht k ell hk hEll hEllN s hs hs₀ hsN
  have hBdd : BddBelow R := ⟨min U L,hLower⟩
  have hI : sInf R ≤ U := csInf_le hBdd hU
  change sInf R = min U L
  apply le_antisymm _ (le_csInf ⟨U,hU⟩ hLower)
  by_cases hs : 0 < s
  · apply le_min hI
    by_contra! hbad
    let δ := (sInf R - L) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨ratio,hr,hlt⟩ := admission_branch_near_mem_ratioSet hk hEll hEllN s hs hsN δ hδ
    have h₁ : sInf R ≤ ratio := csInf_le hBdd hr
    change ratio < L + δ at hlt
    dsimp [δ] at hlt
    linarith
  · have hz : s = 0 := by linarith
    have hU0 : U = 0 := by simp [U,hz,utilizationFloor_zero]
    have hmin : min U L = 0 := by
      change min (utilizationFloor (m+1) k s) _ = 0
      dsimp only [L]
      rw [hz]
      exact expectedDemand_zero_target m k ell hk
    rw [hmin]
    exact hI.trans_eq hU0

#print axioms constant_market_exact
#print axioms jump_rival_admission
#print axioms jump_prophet_lower_bound
#print axioms jump_payoff_upper_bound
#print axioms spike_market_arbitrarily_close
#print axioms admission_branch_sharp
#print axioms zero_demand_payoff
#print axioms exact_expected_demand_ratio

end
end ExpectedDemand
