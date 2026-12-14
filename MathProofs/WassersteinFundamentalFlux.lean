import MathProofs.WassersteinFundamentalPotential
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The exact off-pole flux and its local radial mass. The latter
gives the linear-in-radius integrability needed to normalize the
point source by distributional cutoffs. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def fundamentalFluxFactor (d : ℕ) : ℝ := if d = 2 then 2 else (d:ℝ)-2

set_option maxHeartbeats 1300000 in
theorem sourceFundamentalPotential_gradient {x z : E} (hx : x ≠ z) :
    gradient (sourceFundamentalPotential z) x =
      (-(fundamentalFluxFactor d)*‖x-z‖^(-(d:ℝ))) • (x-z) := by
  let p := 1-(d:ℝ)/2
  let s := ‖x-z‖^2
  have nx : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have s0 : 0 < s := pow_pos nx _
  let J := innerSL ℝ (x-z)
  have D : HasFDerivAt (fun v : E ↦ ‖v-z‖^2) (2 • J) x := by
    simpa only [J,ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id x).sub_const z).norm_sq
  let G := if d = 2 then -s⁻¹ else p*s^(p-1)
  have F : HasDerivAt (fundamentalRadialProfile d) G s := by
    by_cases h : d = 2
    · have e : fundamentalRadialProfile d = fun t ↦ -Real.log t := by
        funext t
        simp [fundamentalRadialProfile,h]
      rw [e]
      simpa only [G,if_pos h] using (Real.hasDerivAt_log s0.ne').neg
    · have e : fundamentalRadialProfile d = fun t ↦ t^p := by
        funext t
        simp [fundamentalRadialProfile,h,p]
      rw [e]
      simpa only [G,if_neg h] using
        (Real.hasDerivAt_rpow_const (p:=p) (x:=s) (Or.inl s0.ne'))
  have H := F.hasFDerivAt.comp x D
  have eq : gradient (sourceFundamentalPotential z) x = (2*G) • (x-z) := by
    apply ext_inner_right ℝ
    intro q
    rw [gradient_inner_eq_fderiv,real_inner_smul_left]
    change fderiv ℝ (fundamentalRadialProfile d ∘ fun v : E ↦ ‖v-z‖^2) x q = _
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply]
    change 2 • inner ℝ (x-z) q * G = (2*G)*inner ℝ (x-z) q
    simp only [nsmul_eq_mul]
    ring
  rw [eq]
  congr 1
  by_cases h : d = 2
  · rw [show G = -s⁻¹ from if_pos h,show fundamentalFluxFactor d = 2 from if_pos h]
    have dc : (d:ℝ) = 2 := by exact_mod_cast h
    rw [dc,Real.rpow_neg nx.le,show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.rpow_natCast]
    dsimp [s]
    ring
  · rw [show G = p*s^(p-1) from if_neg h,show fundamentalFluxFactor d = (d:ℝ)-2 from if_neg h]
    have ep : (2:ℝ)*(p-1) = -(d:ℝ) := by dsimp [p]; ring
    have es : s ^ (p-1) = ‖x-z‖ ^ (-(d:ℝ)) := by
      dsimp [s]
      rw [← Real.rpow_natCast,← Real.rpow_mul nx.le]
      push_cast
      rw [ep]
    rw [es]
    dsimp [p]
    ring

theorem sourceFundamentalPotential_gradient_norm {x z : E} (hx : x ≠ z) (hd : 2 ≤ d) :
    ‖gradient (sourceFundamentalPotential z) x‖ =
      fundamentalFluxFactor d * (‖x-z‖^(d-1))⁻¹ := by
  have nx : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have cf : 0 ≤ fundamentalFluxFactor d := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    unfold fundamentalFluxFactor
    split <;> linarith
  have dn : Nat.succ (d-1) = d := by omega
  rw [sourceFundamentalPotential_gradient hx,norm_smul,norm_mul,norm_neg,
    Real.norm_of_nonneg cf,Real.norm_of_nonneg (Real.rpow_nonneg nx.le _),
    Real.rpow_neg nx.le,Real.rpow_natCast]
  have ep : ‖x-z‖^d = ‖x-z‖^(d-1)*‖x-z‖ :=
    (congrArg (fun n : ℕ ↦ ‖x-z‖^n) dn.symm).trans (pow_succ _ _)
  rw [ep]
  have h : ‖x-z‖ ≠ 0 := nx.ne'
  field_simp [h,pow_ne_zero _ h] <;> ring

set_option maxHeartbeats 1300000 in
theorem radial_inverse_flux_mass (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:E) r, (‖x‖^(d-1))⁻¹ ∂ℒ) =
      (d:ℝ) * (ℒ).real (ball 0 1) * r := by
  have df : 0 < Module.finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using hd
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  let f (t : ℝ) := (Iio r).indicator (fun s ↦ (s^(d-1))⁻¹) t
  have eq : (ball (0:E) r).indicator (fun x : E ↦ (‖x‖^(d-1))⁻¹) =
      fun x ↦ f ‖x‖ := by
    funext x
    by_cases hx : x ∈ ball (0:E) r
    · have hx' : ‖x‖ ∈ Iio r := by simpa only [mem_Iio,mem_ball,dist_zero_right] using hx
      rw [indicator_of_mem hx,show f ‖x‖ = (Iio r).indicator (fun s ↦ (s^(d-1))⁻¹) ‖x‖ from rfl,indicator_of_mem hx']
    · have hx' : ‖x‖ ∉ Iio r := fun h ↦ hx (by simpa only [mem_Iio,mem_ball,dist_zero_right] using h)
      rw [indicator_of_notMem hx,show f ‖x‖ = (Iio r).indicator (fun s ↦ (s^(d-1))⁻¹) ‖x‖ from rfl,indicator_of_notMem hx']
  rw [← integral_indicator isOpen_ball.measurableSet,eq,integral_fun_norm_addHaar,
    finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,← mul_assoc]
  congr 1
  calc
    (∫ t in Ioi (0:ℝ), t ^ (d-1) • f t) =
        ∫ t in Ioi (0:ℝ), (Iio r).indicator (fun _ ↦ (1:ℝ)) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have t0 : 0 < t := ht
      change t^(d-1) • ((Iio r).indicator (fun s ↦ (s^(d-1))⁻¹) t) = (Iio r).indicator (fun _ ↦ (1:ℝ)) t
      by_cases h : t ∈ Iio r
      · rw [indicator_of_mem h,indicator_of_mem h,smul_eq_mul,mul_inv_cancel₀ (pow_ne_zero _ t0.ne')]
      · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio,Set.Ioi_inter_Iio,setIntegral_const]
      simp [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal hr.le]

theorem sourceFundamentalPotential_gradient_ball_mass_at_zero (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:E) r, ‖gradient (sourceFundamentalPotential (0:E)) x‖ ∂ℒ) =
      fundamentalFluxFactor d*((d:ℝ)*(ℒ).real (ball 0 1)*r) := by
  have dp : 0 < d := zero_lt_two.trans_le hd
  have df : 0 < Module.finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using dp
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  have nz : ∀ᵐ x : E ∂ℒ, x ≠ 0 := by
    apply ae_iff.mpr
    have e : {x : E | ¬ x ≠ 0} = {0} := by ext x; simp
    rw [e,measure_singleton]
  have eq : ∀ᵐ x ∂(ℒ).restrict (ball (0:E) r),
      ‖gradient (sourceFundamentalPotential (0:E)) x‖ =
        fundamentalFluxFactor d*(‖x‖^(d-1))⁻¹ := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s:=ball (0:E) r)) nz] with x hx
    simpa only [sub_zero] using sourceFundamentalPotential_gradient_norm hx hd
  rw [integral_congr_ae eq,integral_const_mul,radial_inverse_flux_mass dp hr]

theorem sourceFundamentalPotential_gradient_integrable_on_ball_at_zero (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : E ↦ ‖gradient (sourceFundamentalPotential (0:E)) x‖) (ball 0 r) ℒ := by
  have dp : 0 < d := zero_lt_two.trans_le hd
  have df : 0 < Module.finrank ℝ E := by simpa only [finrank_euclideanSpace_fin] using dp
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos df
  have cf : 0 < fundamentalFluxFactor d := by
    unfold fundamentalFluxFactor
    split
    · norm_num
    · have dh : 2 < d := lt_of_le_of_ne hd (Ne.symm ‹d ≠ 2›)
      have dh' : (2:ℝ) < d := by exact_mod_cast dh
      linarith
  have vol1 : 0 < (ℒ : Measure E).real (ball 0 1) :=
    ENNReal.toReal_pos_iff.mpr ⟨isOpen_ball.measure_pos ℒ (nonempty_ball.mpr zero_lt_one),
      measure_ball_lt_top⟩
  have dc : (0:ℝ) < d := by exact_mod_cast dp
  have pos : 0 < fundamentalFluxFactor d * ((d:ℝ) * (ℒ).real (ball 0 1) * r) := by positivity
  by_contra h
  have ez := integral_undef h
  rw [sourceFundamentalPotential_gradient_ball_mass_at_zero hd hr] at ez
  exact (ne_of_gt pos) ez

#print axioms sourceFundamentalPotential_gradient
#print axioms sourceFundamentalPotential_gradient_norm
#print axioms radial_inverse_flux_mass
#print axioms sourceFundamentalPotential_gradient_ball_mass_at_zero
#print axioms sourceFundamentalPotential_gradient_integrable_on_ball_at_zero
end
end WassersteinHarmonicMapUniqueness
