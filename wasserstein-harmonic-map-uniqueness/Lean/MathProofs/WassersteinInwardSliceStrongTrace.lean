import MathProofs.WassersteinVerticalFTC
import MathProofs.WassersteinWeightedL2Integrals
import Mathlib.MeasureTheory.Integral.Prod

/-! Interior slices with an L² vertical derivative have a strong
one-sided L² limit. No value of the interior function at height zero is
assumed. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [SFinite ρ]
local notation "ℒr" => (volume : Measure ℝ)

set_option maxHeartbeats 1750000 in
theorem inward_slice_sq_distance {F V : X × ℝ → ℝ} {T s t : ℝ}
    (s0 : 0 < s) (st : s ≤ t) (tT : t < T)
    (vI : Integrable (fun z => (V z)^2) (ρ.prod ((ℒr).restrict (Ioo 0 T))))
    (ms : MemLp (fun x => F (x,s)) 2 ρ) (mt : MemLp (fun x => F (x,t)) 2 ρ)
    (FTC : ∀ᵐ x ∂ρ, IntervalIntegrable (fun a => V (x,a)) ℒr s t ∧
      F (x,t)-F (x,s) = ∫ a in s..t, V (x,a)) :
    ‖mt.toLp _ - ms.toLp _‖^2 ≤
      (t-s)*(∫ z, (V z)^2 ∂(ρ.prod ((ℒr).restrict (Ioo 0 T)))) := by
  let σ := (ℒr).restrict (Ioo 0 T)
  have sub : Ioc s t ⊆ Ioo 0 T := fun a ha => ⟨s0.trans ha.1,ha.2.trans_lt tT⟩
  let w := (mt.sub ms)
  rw [← MemLp.toLp_sub,vector_norm_sq_eq_integral w]
  simp_rw [Real.norm_eq_abs,sq_abs]
  have pa : ∀ᵐ x ∂ρ, (F (x,t)-F (x,s))^2 ≤
      (t-s)*(∫ a, (V (x,a))^2 ∂σ) := by
    filter_upwards [vI.prod_right_ae,FTC] with x xi h
    have xi' : Integrable (fun a => (V (x,a))^2) ((ℒr).restrict (Ioc s t)) :=
      xi.mono_measure (Measure.restrict_mono_set _ sub)
    have si : IntervalIntegrable (fun a => (V (x,a))^2) ℒr s t := by
      rw [intervalIntegrable_iff,uIoc_of_le st]
      exact xi'
    have q := vertical_interval_sq_integral_of_integrable st h.1 si
    rw [← h.2,intervalIntegral.integral_of_le st] at q
    have mono : (∫ a in Ioc s t, (V (x,a))^2 ∂ℒr) ≤ ∫ a, (V (x,a))^2 ∂σ := by
      have I := setIntegral_le_integral (s := Ioc s t) xi
        (Eventually.of_forall fun a => sq_nonneg (V (x,a)))
      rw [Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr sub] at I
      exact I
    exact q.trans (mul_le_mul_of_nonneg_left mono (sub_nonneg.mpr st))
  have p := integral_mono_ae w.integrable_sq (vI.integral_prod_left.const_mul (t-s)) pa
  rw [integral_const_mul,← integral_prod _ vI] at p
  exact p

set_option maxHeartbeats 1900000 in
theorem inward_slice_strong_trace {F V : X × ℝ → ℝ} {T : ℝ} (T0 : 0 < T)
    (vI : Integrable (fun z => (V z)^2) (ρ.prod ((ℒr).restrict (Ioo 0 T))))
    (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x => F (x,t)) 2 ρ)
    (FTC : ∀ s t : ℝ, 0 < s → s ≤ t → t < T →
      ∀ᵐ x ∂ρ, IntervalIntegrable (fun a => V (x,a)) ℒr s t ∧
        F (x,t)-F (x,s) = ∫ a in s..t, V (x,a)) :
    let K := fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp (fun x => F (x,t)) else 0
    ∃ a : Lp ℝ 2 ρ, Tendsto K (𝓝[>] (0:ℝ)) (𝓝 a) := by
  classical
  let K (t : ℝ) : Lp ℝ 2 ρ :=
    if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp (fun x => F (x,t)) else 0
  let A : ℝ := ∫ z, (V z)^2 ∂(ρ.prod ((ℒr).restrict (Ioo 0 T)))
  have A0 : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have Q {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (ht : t ∈ Ioo (0:ℝ) T) :
      dist (K s) (K t)^2 ≤ |s-t| * A := by
    rcases le_total s t with h | h
    · rw [dist_comm,dist_eq_norm,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,
        show K s = _ from dif_pos hs,show K t = _ from dif_pos ht]
      exact inward_slice_sq_distance hs.1 h ht.2 vI (m s hs) (m t ht) (FTC s t hs.1 h ht.2)
    · rw [dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr h),
        show K s = _ from dif_pos hs,show K t = _ from dif_pos ht]
      exact inward_slice_sq_distance ht.1 h hs.2 vI (m t ht) (m s hs) (FTC t s ht.1 h hs.2)
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨Filter.map_neBot,?_⟩
  intro ε ε0
  let δ := min T (ε^2/(A+1))
  have δ0 : 0 < δ := lt_min T0 (by positivity)
  have P : Ioo (0:ℝ) δ ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT δ0
  refine ⟨K '' Ioo 0 δ,Filter.mem_map.mpr (Filter.mem_of_superset P (subset_preimage_image _ _)),?_⟩
  rintro x ⟨s,hs,rfl⟩ y ⟨t,ht,rfl⟩
  have hs' : s ∈ Ioo (0:ℝ) T := ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩
  have ht' : t ∈ Ioo (0:ℝ) T := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have hD : |s-t| < δ := (abs_lt).2 ⟨by linarith [hs.1,ht.2],by linarith [ht.1,hs.2]⟩
  have H : |s-t| < ε^2/(A+1) := hD.trans_le (min_le_right _ _)
  have P' : |s-t| * A < ε^2 := by
    have H' := (lt_div_iff₀ (by positivity : 0 < A+1)).mp H
    nlinarith only [H',abs_nonneg (s-t)]
  exact (sq_lt_sq₀ dist_nonneg ε0.le).mp ((Q hs' ht').trans_lt P')

theorem smooth_inward_slice_strong_trace {F V : X × ℝ → ℝ} {T : ℝ} (T0 : 0 < T)
    (vI : Integrable (fun z => (V z)^2) (ρ.prod ((ℒr).restrict (Ioo 0 T))))
    (m : ∀ t ∈ Ioo (0:ℝ) T, MemLp (fun x => F (x,t)) 2 ρ)
    (smooth : ∀ᵐ x ∂ρ, ContDiffOn ℝ 1 (fun t => F (x,t)) (Ioo 0 T))
    (der : ∀ᵐ x ∂ρ, ∀ t ∈ Ioo (0:ℝ) T, deriv (fun a => F (x,a)) t = V (x,t)) :
    let K := fun t : ℝ => if h : t ∈ Ioo (0:ℝ) T then (m t h).toLp (fun x => F (x,t)) else 0
    ∃ a : Lp ℝ 2 ρ, Tendsto K (𝓝[>] (0:ℝ)) (𝓝 a) := by
  apply inward_slice_strong_trace T0 vI m
  intro s t s0 st tT
  filter_upwards [smooth,der] with x xs xd
  have mem (a : ℝ) (ha : a ∈ uIcc s t) : a ∈ Ioo (0:ℝ) T := by
    rw [uIcc_of_le st] at ha
    exact ⟨s0.trans_le ha.1,ha.2.trans_lt tT⟩
  have C : ContinuousOn (fun a => V (x,a)) (uIcc s t) := by
    apply ContinuousOn.congr ?_ (fun y hy => (xd y (mem y hy)).symm)
    exact (xs.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono mem
  have I : IntervalIntegrable (fun a => V (x,a)) ℒr s t := C.intervalIntegrable
  refine ⟨I,?_⟩
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a ha => by
    have H := ((xs a (mem a ha)).contDiffAt (isOpen_Ioo.mem_nhds (mem a ha))).differentiableAt le_rfl
    exact (xd a (mem a ha)) ▸ H.hasDerivAt) I

#print axioms inward_slice_sq_distance
#print axioms inward_slice_strong_trace
#print axioms smooth_inward_slice_strong_trace
end
end WassersteinHarmonicMapUniqueness
