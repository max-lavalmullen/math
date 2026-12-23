import MathProofs.WassersteinBallRigidCharts
import MathProofs.WassersteinDirichletCutoffLimit
import MathProofs.WassersteinZeroTraceChart
import MathProofs.WassersteinDiskCollarCharts
import MathProofs.WassersteinDiskRadialCutoff

/-! Actual zero-Dirichlet graph membership on the disk follows
from vanishing coordinate inward approach on its four plaques. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "E" => SourceEuclidean 2
local notation "X" => (Fin 1 → ℝ)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (Measure.prod (volume : Measure X) (volume : Measure ℝ))
local notation "Ω" => (Metric.ball (0:E) 1)

def diskCollarShear : (X × ℝ) ≃ᵐ (X × ℝ) where
  toFun z := (z.1,z.2+diskCollarEdge z.1)
  invFun z := (z.1,z.2-diskCollarEdge z.1)
  left_inv z := Prod.ext rfl (by simp)
  right_inv z := Prod.ext rfl (by simp)
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add
    (diskCollarEdge_measurable.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub
    (diskCollarEdge_measurable.comp measurable_fst))

def diskCollarInward (k : Fin 2 × Bool) : (X × ℝ) ≃ᵐ E :=
  diskCollarShear.trans (sobRigidChart k.1 (diskCollarIsometry k.2) 0)

theorem diskCollarInward_apply (k : Fin 2 × Bool) (z : X × ℝ) :
    diskCollarInward k z = diskCollarChart k.1 k.2 (z.1,z.2+diskCollarEdge z.1) := by
  change diskCollarIsometry k.2 (vertical_coord k.1 (z.1,z.2+diskCollarEdge z.1)) + 0 = _
  simp [diskCollarChart]

theorem diskCollarInward_preserving (k : Fin 2 × Bool) :
    MeasurePreserving (diskCollarInward k) ν ℒ := by
  have h := (diskCollarChart_preserving k.1 k.2).comp
    (graphShear_measurePreserving (volume : Measure X) diskCollarEdge_measurable)
  exact (show (fun z ↦ diskCollarChart k.1 k.2 (z.1,z.2+diskCollarEdge z.1)) =
    (⇑(diskCollarInward k)) from (funext (diskCollarInward_apply k)).symm) ▸ h

theorem diskCollarEnergy_le_sum {F : E → ℝ} (hF : Integrable F ℒ) (posF : ∀ y, 0 ≤ F y)
    {δ : ℝ} (hδ : δ ≤ (1:ℝ)/4) :
    (∫ y in {y : E | 0 < unitBallDepth y ∧ unitBallDepth y ≤ 2*δ}, F y ∂ℒ) ≤
    ∑ k : Fin 2 × Bool, ∫ z in diskCollarBase ×ˢ Ioc 0 (4*δ), F (diskCollarInward k z) ∂ν := by
  classical
  let D := {y : E | 0 < unitBallDepth y ∧ unitBallDepth y ≤ 2*δ}
  let S := diskCollarBase ×ˢ Ioc (0:ℝ) (4*δ)
  let J (k : Fin 2 × Bool) := diskCollarInward k '' S
  have depth : Continuous (unitBallDepth (d:=2)) := continuous_const.sub (continuous_norm.pow 2)
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const depth.measurable).inter
      (measurableSet_le depth.measurable measurable_const)
  have hS : MeasurableSet S := diskCollarBase_measurable.prod measurableSet_Ioc
  have hJ (k : Fin 2 × Bool) : MeasurableSet (J k) :=
    (diskCollarInward k).measurableEmbedding.measurableSet_image' hS
  have bd : ∀ y, D.indicator F y ≤ ∑ k : Fin 2 × Bool, (J k).indicator F y := by
    intro y
    have poss (k : Fin 2 × Bool) : 0 ≤ (J k).indicator F y :=
      by by_cases h : y ∈ J k <;> simp [h,posF y]
    by_cases hy : y ∈ D
    · obtain ⟨i,b,x,hx,t,ht,eq⟩ := diskCollarChart_covers hδ hy
      have hM : y ∈ J (i,b) := ⟨(x,t),⟨hx,ht⟩,(diskCollarInward_apply (i,b) _).trans eq.symm⟩
      rw [indicator_of_mem hy,← indicator_of_mem hM F]
      exact Finset.single_le_sum (fun k _ ↦ poss k) (Finset.mem_univ (i,b))
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg fun k _ ↦ poss k
  have L := integral_mono (hF.indicator hD)
    (integrable_finset_sum _ fun k _ ↦ hF.indicator (hJ k)) bd
  rw [integral_indicator hD,integral_finset_sum _ (fun k _ ↦ hF.indicator (hJ k))] at L
  refine L.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_indicator (hJ k)]
  exact (diskCollarInward_preserving k).setIntegral_image_emb
    (diskCollarInward k).measurableEmbedding F S

theorem disk_weak_zero_approach_dirichlet {f : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (out : ∀ᵐ x ∂ℒ, x ∉ Ω → f x = 0 ∧ G x = 0)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    (tr : ∀ k : Fin 2 × Bool, ∀ᵐ x ∂(volume : Measure X).restrict diskCollarBase,
      Tendsto (fun t ↦ f (diskCollarInward k (x,t))) (𝓝[Ioc 0 (1/4:ℝ)] 0) (𝓝 0)) :
    (mf.toLp f,mg.toLp G) ∈ zeroDirichletGraph Ω := by
  let δ (n : ℕ) : ℝ := (1/16:ℝ)/((n:ℝ)+1)
  have δp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have δB (n : ℕ) : δ n ≤ (1:ℝ)/16 := by
    apply div_le_self (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have δa : Antitone δ := by
    intro i j h
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr h) _
  have δl : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(1/16:ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  let s (n : ℕ) := 4*δ n
  have sa : Antitone s := fun _ _ h ↦ mul_le_mul_of_nonneg_left (δa h) (by norm_num)
  have sl : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_const_nhds (x:=(4:ℝ))).mul δl
  have LL (k : Fin 2 × Bool) : Tendsto
      (fun n ↦ (∫ z in diskCollarBase ×ˢ Ioc 0 (s n), (f (diskCollarInward k z))^2 ∂ν) / (s n)^2)
      atTop (𝓝 0) := by
    have H := weak_zero_approach_strip_energy Metric.isOpen_ball Metric.isBounded_ball
      (metric_ball_hasRigidLipschitzBoundaryCharts (0:E) (by norm_num)) mf mg weak
      (diskCollarChart_preserving k.1 k.2) (diskCollarChart_line k.1 k.2)
      diskCollarEdge_measurable diskCollarBase_measurable (show 0 < (1/4:ℝ) by norm_num)
      (fun _ hx _ ht ↦ diskCollarChart_inward k.1 k.2 hx ht)
      (by simpa only [diskCollarInward_apply] using tr k)
    simpa only [diskCollarInward_apply] using
      H.2 (s := s) (fun n ↦ mul_pos (by norm_num) (δp n)) (fun n ↦ by dsimp [s]; linarith [δB n]) sa sl
  let D (n : ℕ) := {y : E | 0 < unitBallDepth y ∧ unitBallDepth y ≤ 2*δ n}
  have iF : Integrable (fun y ↦ (f y)^2) ℒ := by
    simpa [Real.norm_eq_abs,sq_abs] using mf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hdl : Tendsto (fun n ↦ (∫ y in D n, (f y)^2 ∂ℒ) / (δ n)^2) atTop (𝓝 0) := by
    have SS := tendsto_finset_sum (Finset.univ : Finset (Fin 2 × Bool)) (fun k _ ↦ LL k)
    simp only [Finset.sum_const_zero] at SS
    have L := (tendsto_const_nhds (x:=(16:ℝ))).mul SS
    simp only [mul_zero] at L
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
    · intro n; exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    · intro n
      have C := diskCollarEnergy_le_sum iF (fun _ ↦ sq_nonneg _) ((δB n).trans (by norm_num))
      have R := div_le_div_of_nonneg_right C (sq_nonneg (δ n))
      rw [Finset.sum_div] at R
      refine R.trans_eq ?_
      change (∑ k : Fin 2 × Bool, (∫ z in diskCollarBase ×ˢ Ioc 0 (s n),
        (f (diskCollarInward k z))^2 ∂ν) / (δ n)^2) =
        16*(∑ k : Fin 2 × Bool, (∫ z in diskCollarBase ×ˢ Ioc 0 (s n),
        (f (diskCollarInward k z))^2 ∂ν) / (s n)^2)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [s]
      field_simp [(δp n).ne']
      <;> ring
  let χ (n : ℕ) := unitBallRadialCutoff (d:=2) (δ n)
  let sm (n : ℕ) := unitBallRadialCutoff_smooth (d:=2) (δ n)
  obtain ⟨K,hK,KB⟩ := unitBallRadialCutoff_grad_bound (d:=2)
  have B (n : ℕ) (x : E) : ‖gradient (χ n) x‖ ≤ K/δ n := by
    refine (KB _ (δp n) x).trans ?_
    by_cases hx : x ∈ D n
    · exact le_of_eq (indicator_of_mem hx _)
    · rw [indicator_of_notMem hx]; positivity
  have mErr (n : ℕ) : MemLp (fun x ↦ f x • gradient (χ n) x) 2 ℒ :=
    w_l2_vector_multiplier_mem
      ((gradient_contDiff_supported (sm n) (unitBallRadialCutoff_support (δp n)).1).1.aestronglyMeasurable)
      mf (Eventually.of_forall (B n))
  have Err : Tendsto (fun n ↦ ∫ x, ‖f x • gradient (χ n) x‖^2 ∂ℒ) atTop (𝓝 0) := by
    have L := (tendsto_const_nhds (x:=K^2)).mul hdl
    simp only [mul_zero] at L
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
    · exact fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · intro n
      have mD : MeasurableSet (D n) := by
        have cc : Continuous (unitBallDepth (d:=2)) := continuous_const.sub (continuous_norm.pow 2)
        exact (measurableSet_lt measurable_const cc.measurable).inter
          (measurableSet_le cc.measurable measurable_const)
      have qb (x : E) : ‖f x • gradient (χ n) x‖^2 ≤
          (D n).indicator (fun y ↦ (K/δ n)^2 * (f y)^2) x := by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        by_cases hx : x ∈ D n
        · rw [indicator_of_mem hx, mul_comm ((K/δ n)^2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (B n x) _) (sq_nonneg _)
        · have H := KB _ (δp n) x
          rw [show {x : E | 0 < unitBallDepth x ∧ unitBallDepth x ≤ 2*δ n} = D n from rfl,
            indicator_of_notMem hx] at H
          rw [indicator_of_notMem hx,le_antisymm H (norm_nonneg _)]
          simp
      have Q := integral_mono ((mErr n).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
        ((iF.const_mul ((K/δ n)^2)).indicator mD) qb
      rw [integral_indicator mD,integral_const_mul] at Q
      convert Q using 1
      ring
  apply weak_dirichlet_graph_of_cutoffs Metric.isOpen_ball mf mg out weak χ sm
    (fun n ↦ (unitBallRadialCutoff_support (δp n)).1)
    (fun n ↦ (unitBallRadialCutoff_support (δp n)).2)
    (fun _ _ ↦ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) _ mErr Err
  intro x hx
  have yp := (unitBallDepth_pos_iff x).2 hx
  have lim2 := (tendsto_const_nhds (x:=(2:ℝ))).mul δl
  simp only [mul_zero] at lim2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim2.eventually (Iio_mem_nhds yp)] with n hn
  exact (sourceEntropyTransition_one (δp n) (show 2*δ n ≤ unitBallDepth x from hn.le)).symm

theorem disk_weak_zero_representative_dirichlet {f : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (out : ∀ᵐ x ∂ℒ, x ∉ Ω → f x = 0 ∧ G x = 0)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    (tr : ∀ k : Fin 2 × Bool, ∀ᵐ x ∂(volume : Measure X).restrict diskCollarBase,
      ∃ p : ℝ → ℝ,
        p =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (1/4:ℝ))]
          (fun t ↦ f (diskCollarInward k (x,t))) ∧
        Tendsto p (𝓝[Ioc 0 (1/4:ℝ)] 0) (𝓝 0)) :
    (mf.toLp f,mg.toLp G) ∈ zeroDirichletGraph Ω := by
  let δ (n : ℕ) : ℝ := (1/16:ℝ)/((n:ℝ)+1)
  have δp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have δB (n : ℕ) : δ n ≤ (1:ℝ)/16 := by
    apply div_le_self (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have δa : Antitone δ := by
    intro i j h
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr h) _
  have δl : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(1/16:ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  let s (n : ℕ) := 4*δ n
  have sa : Antitone s := fun _ _ h ↦ mul_le_mul_of_nonneg_left (δa h) (by norm_num)
  have sl : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_const_nhds (x:=(4:ℝ))).mul δl
  have LL (k : Fin 2 × Bool) : Tendsto
      (fun n ↦ (∫ z in diskCollarBase ×ˢ Ioc 0 (s n), (f (diskCollarInward k z))^2 ∂ν) / (s n)^2)
      atTop (𝓝 0) := by
    have H := weak_zero_representative_strip_energy Metric.isOpen_ball Metric.isBounded_ball
      (metric_ball_hasRigidLipschitzBoundaryCharts (0:E) (by norm_num)) mf mg weak
      (diskCollarChart_preserving k.1 k.2) (diskCollarChart_line k.1 k.2)
      diskCollarEdge_measurable diskCollarBase_measurable (show 0 < (1/4:ℝ) by norm_num)
      (fun _ hx _ ht ↦ diskCollarChart_inward k.1 k.2 hx ht)
      (by simpa only [diskCollarInward_apply] using tr k)
    simpa only [diskCollarInward_apply] using
      H.2 (s := s) (fun n ↦ mul_pos (by norm_num) (δp n)) (fun n ↦ by dsimp [s]; linarith [δB n]) sa sl
  let D (n : ℕ) := {y : E | 0 < unitBallDepth y ∧ unitBallDepth y ≤ 2*δ n}
  have iF : Integrable (fun y ↦ (f y)^2) ℒ := by
    simpa [Real.norm_eq_abs,sq_abs] using mf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hdl : Tendsto (fun n ↦ (∫ y in D n, (f y)^2 ∂ℒ) / (δ n)^2) atTop (𝓝 0) := by
    have SS := tendsto_finset_sum (Finset.univ : Finset (Fin 2 × Bool)) (fun k _ ↦ LL k)
    simp only [Finset.sum_const_zero] at SS
    have L := (tendsto_const_nhds (x:=(16:ℝ))).mul SS
    simp only [mul_zero] at L
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
    · intro n; exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    · intro n
      have C := diskCollarEnergy_le_sum iF (fun _ ↦ sq_nonneg _) ((δB n).trans (by norm_num))
      have R := div_le_div_of_nonneg_right C (sq_nonneg (δ n))
      rw [Finset.sum_div] at R
      refine R.trans_eq ?_
      change (∑ k : Fin 2 × Bool, (∫ z in diskCollarBase ×ˢ Ioc 0 (s n),
        (f (diskCollarInward k z))^2 ∂ν) / (δ n)^2) =
        16*(∑ k : Fin 2 × Bool, (∫ z in diskCollarBase ×ˢ Ioc 0 (s n),
        (f (diskCollarInward k z))^2 ∂ν) / (s n)^2)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [s]
      field_simp [(δp n).ne']
      <;> ring
  let χ (n : ℕ) := unitBallRadialCutoff (d:=2) (δ n)
  let sm (n : ℕ) := unitBallRadialCutoff_smooth (d:=2) (δ n)
  obtain ⟨K,hK,KB⟩ := unitBallRadialCutoff_grad_bound (d:=2)
  have B (n : ℕ) (x : E) : ‖gradient (χ n) x‖ ≤ K/δ n := by
    refine (KB _ (δp n) x).trans ?_
    by_cases hx : x ∈ D n
    · exact le_of_eq (indicator_of_mem hx _)
    · rw [indicator_of_notMem hx]; positivity
  have mErr (n : ℕ) : MemLp (fun x ↦ f x • gradient (χ n) x) 2 ℒ :=
    w_l2_vector_multiplier_mem
      ((gradient_contDiff_supported (sm n) (unitBallRadialCutoff_support (δp n)).1).1.aestronglyMeasurable)
      mf (Eventually.of_forall (B n))
  have Err : Tendsto (fun n ↦ ∫ x, ‖f x • gradient (χ n) x‖^2 ∂ℒ) atTop (𝓝 0) := by
    have L := (tendsto_const_nhds (x:=K^2)).mul hdl
    simp only [mul_zero] at L
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
    · exact fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    · intro n
      have mD : MeasurableSet (D n) := by
        have cc : Continuous (unitBallDepth (d:=2)) := continuous_const.sub (continuous_norm.pow 2)
        exact (measurableSet_lt measurable_const cc.measurable).inter
          (measurableSet_le cc.measurable measurable_const)
      have qb (x : E) : ‖f x • gradient (χ n) x‖^2 ≤
          (D n).indicator (fun y ↦ (K/δ n)^2 * (f y)^2) x := by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        by_cases hx : x ∈ D n
        · rw [indicator_of_mem hx, mul_comm ((K/δ n)^2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (B n x) _) (sq_nonneg _)
        · have H := KB _ (δp n) x
          rw [show {x : E | 0 < unitBallDepth x ∧ unitBallDepth x ≤ 2*δ n} = D n from rfl,
            indicator_of_notMem hx] at H
          rw [indicator_of_notMem hx,le_antisymm H (norm_nonneg _)]
          simp
      have Q := integral_mono ((mErr n).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))
        ((iF.const_mul ((K/δ n)^2)).indicator mD) qb
      rw [integral_indicator mD,integral_const_mul] at Q
      convert Q using 1
      ring
  apply weak_dirichlet_graph_of_cutoffs Metric.isOpen_ball mf mg out weak χ sm
    (fun n ↦ (unitBallRadialCutoff_support (δp n)).1)
    (fun n ↦ (unitBallRadialCutoff_support (δp n)).2)
    (fun _ _ ↦ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩) _ mErr Err
  intro x hx
  have yp := (unitBallDepth_pos_iff x).2 hx
  have lim2 := (tendsto_const_nhds (x:=(2:ℝ))).mul δl
  simp only [mul_zero] at lim2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim2.eventually (Iio_mem_nhds yp)] with n hn
  exact (sourceEntropyTransition_one (δp n) (show 2*δ n ≤ unitBallDepth x from hn.le)).symm

#print axioms diskCollarInward_preserving
#print axioms diskCollarEnergy_le_sum
#print axioms disk_weak_zero_approach_dirichlet
#print axioms disk_weak_zero_representative_dirichlet
end
end WassersteinHarmonicMapUniqueness
