import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Finite-mass exchange certificate for optimality of an actual coupling.
The exchange uses the joint draw of a tuple, so repeated support points and
overlapping neighborhoods do not require an illicit disjointness assumption. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

def IntegralOptimalCoupling (c : BoundedContinuousFunction (X × Y) ℝ)
    (π : Measure (X × Y)) : Prop :=
  ∀ τ, τ.map Prod.fst = π.map Prod.fst → τ.map Prod.snd = π.map Prod.snd →
    (∫ z, c z ∂π) ≤ ∫ z, c z ∂τ

omit [SecondCountableTopology X] in
theorem integral_optimal_no_submeasure_exchange
    {c : BoundedContinuousFunction (X × Y) ℝ} {π a b : Measure (X × Y)}
    [IsFiniteMeasure π] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (opt : IntegralOptimalCoupling c π) (sub : a ≤ π)
    (f : a.map Prod.fst = b.map Prod.fst) (s : a.map Prod.snd = b.map Prod.snd) :
    (∫ z, c z ∂a) ≤ ∫ z, c z ∂b := by
  let σ := π-a
  haveI : IsFiniteMeasure σ := isFiniteMeasure_of_le π Measure.sub_le
  have eq : σ+a = π := Measure.sub_add_cancel_of_le sub
  have opt' := opt (σ+b) (by
    rw [← eq,Measure.map_add _ _ measurable_fst,Measure.map_add _ _ measurable_fst,f]) (by
    rw [← eq,Measure.map_add _ _ measurable_snd,Measure.map_add _ _ measurable_snd,s])
  rw [← eq,integral_add_measure (c.integrable σ) (c.integrable a),
    integral_add_measure (c.integrable σ) (c.integrable b)] at opt'
  linarith

theorem map_finset_measure {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {F : A → B} (hF : Measurable F) (s : Finset ι) (ρ : ι → Measure A) :
    (∑ i ∈ s, ρ i).map F = ∑ i ∈ s, (ρ i).map F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi,Measure.map_add _ _ hF,ih]

omit [SecondCountableTopology X] in
theorem optimal_no_tuple_exchange {ι : Type*} [Fintype ι]
    {c : BoundedContinuousFunction (X × Y) ℝ} {π : Measure (X × Y)}
    [IsFiniteMeasure π] (opt : IntegralOptimalCoupling c π)
    (ρ : Measure (ι → X × Y)) [IsFiniteMeasure ρ] (σ : Equiv.Perm ι)
    {δ : ℝ≥0∞} (dp : δ ≠ 0) (df : δ ≠ ⊤)
    (sub : (∑ i, δ • ρ.map (fun z ↦ z i)) ≤ π) :
    (∫ z, (∑ i, c (z i)) ∂ρ) ≤ ∫ z, (∑ i, c ((z i).1,(z (σ i)).2)) ∂ρ := by
  let P (i : ι) (z : ι → X × Y) := z i
  let Q (i : ι) (z : ι → X × Y) := ((z i).1,(z (σ i)).2)
  have mP (i : ι) : Measurable (P i) := measurable_pi_apply i
  have mQ (i : ι) : Measurable (Q i) :=
    (measurable_fst.comp (mP i)).prodMk (measurable_snd.comp (mP (σ i)))
  let a := ∑ i, δ • ρ.map (P i)
  let b := ∑ i, δ • ρ.map (Q i)
  have fa (i : ι) : IsFiniteMeasure (δ • ρ.map (P i)) := Measure.smul_finite _ df
  have fb (i : ι) : IsFiniteMeasure (δ • ρ.map (Q i)) := Measure.smul_finite _ df
  haveI : IsFiniteMeasure a := ⟨by
    simp only [a,Measure.coe_finset_sum,Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i _ ↦ (fa i).measure_univ_lt_top)⟩
  haveI : IsFiniteMeasure b := ⟨by
    simp only [b,Measure.coe_finset_sum,Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i _ ↦ (fb i).measure_univ_lt_top)⟩
  have f : a.map Prod.fst = b.map Prod.fst := by
    simp only [a,b,map_finset_measure measurable_fst,Measure.map_smul,
      Measure.map_map measurable_fst (mP _),Measure.map_map measurable_fst (mQ _)]
    rfl
  have s : a.map Prod.snd = b.map Prod.snd := by
    simp only [a,b,map_finset_measure measurable_snd,Measure.map_smul,
      Measure.map_map measurable_snd (mP _),Measure.map_map measurable_snd (mQ _)]
    exact (Equiv.sum_comp σ (fun i ↦ δ • ρ.map (Prod.snd ∘ P i))).symm
  have h := integral_optimal_no_submeasure_exchange opt (show a ≤ π from sub) f s
  have int {F : (ι → X × Y) → X × Y} (mF : Measurable F) :
      Integrable (fun z ↦ c (F z)) ρ :=
    (c.integrable (ρ.map F)).comp_measurable mF
  have I (F : ι → (ι → X × Y) → X × Y) (mF : ∀ i, Measurable (F i)) :
      (∫ z, c z ∂(∑ i, δ • ρ.map (F i))) = δ.toReal * (∫ z, (∑ i, c (F i z)) ∂ρ) := by
    rw [integral_finset_sum_measure (fun i _ ↦ by
      letI : IsFiniteMeasure (δ • ρ.map (F i)) := Measure.smul_finite _ df
      exact c.integrable _),integral_finset_sum _ (fun i _ ↦ int (mF i)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_smul_measure,smul_eq_mul,integral_map (mF i).aemeasurable c.continuous.measurable.aestronglyMeasurable]
  change (∫ z, c z ∂(∑ i, δ • ρ.map (P i))) ≤ (∫ z, c z ∂(∑ i, δ • ρ.map (Q i))) at h
  rw [I P mP,I Q mQ] at h
  exact (mul_le_mul_left (ENNReal.toReal_pos dp df)).mp h

omit [SecondCountableTopology X] in
theorem integral_optimal_support_permutation {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : BoundedContinuousFunction (X × Y) ℝ} {π : Measure (X × Y)}
    [IsFiniteMeasure π] (opt : IntegralOptimalCoupling c π) (σ : Equiv.Perm ι)
    (p : ι → X × Y) (hp : ∀ i, p i ∈ π.support) :
    (∑ i, c (p i)) ≤ ∑ i, c ((p i).1,(p (σ i)).2) := by
  classical
  let f (z : ι → X × Y) : ℝ := ∑ i, c (z i)
  let g (z : ι → X × Y) : ℝ := ∑ i, c ((z i).1,(z (σ i)).2)
  by_contra! H
  change g p < f p at H
  let ε := (f p-g p)/2
  have ep : 0 < ε := by dsimp [ε]; linarith
  have cf : Continuous f := continuous_finset_sum _ (fun i _ ↦ c.continuous.comp (continuous_apply i))
  have cg : Continuous g := continuous_finset_sum _ (fun i _ ↦ c.continuous.comp
    (((continuous_apply i).fst).prodMk ((continuous_apply (σ i)).snd)))
  have near : {z | ε < f z-g z} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (cf.sub cg)).mem_nhds (by
      change ε < f p-g p; dsimp [ε]; linarith)
  rw [nhds_pi] at near
  obtain ⟨J,U,Uₙ,Ugood⟩ := Filter.mem_pi'.1 near
  have ch (i : ι) : ∃ V : Set (X × Y), V ⊆ U i ∧ IsOpen V ∧ p i ∈ V :=
    mem_nhds_iff.1 (Uₙ i)
  choose V vU vo vp using ch
  have fair (z : ι → X × Y) (hz : ∀ i, z i ∈ V i) : ε < f z-g z :=
    Ugood (fun i _ ↦ vU i (hz i))
  have pos (i : ι) : 0 < π (V i) := (mem_support_iff_forall _).mp (hp i) _ ((vo i).mem_nhds (vp i))
  let w (i : ι) := (π (V i))⁻¹
  let ν (i : ι) := w i • π.restrict (V i)
  have w0 (i : ι) : w i ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have wf (i : ι) : w i ≠ ⊤ := ENNReal.inv_ne_top.mpr (pos i).ne'
  letI ans (i : ι) : IsProbabilityMeasure (ν i) := ⟨by
    dsimp only [ν]
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (pos i).ne' (measure_ne_top _ _)⟩
  let ρ := Measure.pi ν
  haveI : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  have mar (i : ι) : ρ.map (fun z ↦ z i) = ν i :=
    (measurePreserving_eval ν i).map_eq
  let W := ∑ i, w i
  have wf' : W ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ ↦ wf i)
  have wp : W ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ne_of_gt ((bot_lt_iff_ne_bot.mpr (w0 i)).trans_le
      (Finset.single_le_sum (f:=w) (fun _ _ ↦ zero_le _) (Finset.mem_univ i)))
  let δ := W⁻¹
  have dp : δ ≠ 0 := ENNReal.inv_ne_zero.mpr wf'
  have df : δ ≠ ⊤ := ENNReal.inv_ne_top.mpr wp
  have sub : (∑ i, δ • ρ.map (fun z ↦ z i)) ≤ π := by
    apply Measure.le_iff.mpr
    intro S mS
    simp only [mar,Measure.coe_finset_sum,Finset.sum_apply,ν,Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ ∑ i, δ * (w i * π S) := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_left' (mul_le_mul_left' (Measure.restrict_le_self S) _) _)
      _ = π S := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul,← Finset.mul_sum,show ∑ i, w i = W from rfl,
          ENNReal.inv_mul_cancel wp wf',one_mul]
  have h := optimal_no_tuple_exchange opt ρ σ dp df sub
  have A (i : ι) : ∀ᵐ z ∂ρ, z i ∈ V i := by
    apply (ae_map_iff (μ:=ρ) (p:=fun x : X × Y ↦ x ∈ V i)
      (measurable_pi_apply i).aemeasurable (vo i).measurableSet).1
    rw [mar i]
    exact (Measure.smul_absolutelyContinuous (μ:=π.restrict (V i)) (c:=w i)).ae_le
      (ae_restrict_mem (vo i).measurableSet)
  have le : ∀ᵐ z ∂ρ, g z+ε ≤ f z := by
    filter_upwards [ae_all_iff.mpr A] with z hz
    linarith [fair z hz]
  have int (F : (ι → X × Y) → X × Y) (mF : Measurable F) :
      Integrable (fun z ↦ c (F z)) ρ :=
    (c.integrable (ρ.map F)).comp_measurable mF
  have fi : Integrable f ρ := integrable_finset_sum _ (fun i _ ↦ int _ (measurable_pi_apply i))
  have gi : Integrable g ρ := integrable_finset_sum _ (fun i _ ↦ int _
    ((measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_snd.comp (measurable_pi_apply (σ i)))))
  have I := integral_mono_ae (gi.add (integrable_const ε)) fi le
  change (∫ z, g z+ε ∂ρ) ≤ ∫ z, f z ∂ρ at I
  rw [integral_add gi (integrable_const ε),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at I
  change (∫ z, f z ∂ρ) ≤ ∫ z, g z ∂ρ at h
  linarith

#print axioms integral_optimal_support_permutation
#print axioms integral_optimal_no_submeasure_exchange
#print axioms optimal_no_tuple_exchange
end
end WassersteinHarmonicMapUniqueness
