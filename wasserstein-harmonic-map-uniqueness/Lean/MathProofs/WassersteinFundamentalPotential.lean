import MathProofs.WassersteinAnnularLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact unnormalized Newtonian/logarithmic potential. This is the
regular-off-pole ingredient for constructing the Dirichlet Green
function from the canonical continuous boundary kernel. No
distributional delta normalization or Green estimates are claimed. -/
open Set Filter Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

def fundamentalRadialProfile (d : ℕ) (s : ℝ) : ℝ :=
  if d = 2 then -Real.log s else s^(1-(d:ℝ)/2)

def sourceFundamentalPotential (z x : E) : ℝ :=
  fundamentalRadialProfile d (‖x-z‖^2)

theorem fundamentalRadialProfile_contDiffAt {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (fundamentalRadialProfile d) s := by
  by_cases h : d = 2
  · have e : fundamentalRadialProfile d = fun x ↦ -Real.log x := by
      funext x
      simp [fundamentalRadialProfile,h]
    rw [e]
    exact (Real.contDiffAt_log.mpr hs).neg
  · have e : fundamentalRadialProfile d = fun x ↦ x^(1-(d:ℝ)/2) := by
      funext x
      simp [fundamentalRadialProfile,h]
    rw [e]
    exact Real.contDiffAt_rpow_const_of_ne hs

theorem sourceFundamentalPotential_contDiffAt {x z : E} (h : x ≠ z) :
    ContDiffAt ℝ ∞ (sourceFundamentalPotential z) x := by
  have b : ‖x-z‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have c : ContDiff ℝ ∞ (fun y : E ↦ y-z) := contDiff_id.sub contDiff_const
  exact (fundamentalRadialProfile_contDiffAt b).comp x (((contDiff_norm_sq ℝ).comp c).contDiffAt)

set_option maxHeartbeats 1300000 in
theorem sourceFundamentalPotential_laplacian_zero {z x : E} (h : x ≠ z) :
    Δ (sourceFundamentalPotential z) x = 0 := by
  let s := ‖x-z‖^2
  have s0 : 0 < s := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  change Δ (fun a : E ↦ (fun b : E ↦ fundamentalRadialProfile d (‖b‖^2)) (a-z)) x = 0
  rw [laplacian_translated_test (fun b : E ↦ fundamentalRadialProfile d (‖b‖^2)) z x]
  by_cases dd : d = 2
  · have e : fundamentalRadialProfile d = fun t ↦ -Real.log t := by
      funext t
      simp only [fundamentalRadialProfile,if_pos dd]
    rw [e]
    have F : ∀ᶠ t in 𝓝 s, HasDerivAt (fun a ↦ -Real.log a) (-t⁻¹) t := by
      filter_upwards [(isOpen_ne.mem_nhds s0.ne')] with t ht
      exact (Real.hasDerivAt_log ht).neg
    have G : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (s^2)⁻¹ s := by
      simpa only [neg_neg] using (hasDerivAt_inv s0.ne').neg
    rw [laplacian_radial_normSq F G]
    change 2*(d:ℝ)*(-s⁻¹) + 4*s*(s^2)⁻¹ = 0
    rw [dd]
    field_simp [s0.ne']
    <;> ring
  · let p : ℝ := 1-(d:ℝ)/2
    have eq : fundamentalRadialProfile d = fun t ↦ t^p := by
      funext t
      simp only [fundamentalRadialProfile,if_neg dd,p]
    rw [eq]
    have F : ∀ᶠ t in 𝓝 s, HasDerivAt (fun a ↦ a^p) (p*t^(p-1)) t := by
      filter_upwards [(isOpen_ne.mem_nhds s0.ne')] with t ht
      exact Real.hasDerivAt_rpow_const (Or.inl ht)
    have G : HasDerivAt (fun t : ℝ ↦ p*t^(p-1)) (p*(p-1)*s^(p-2)) s := by
      have h' := (Real.hasDerivAt_rpow_const (p:=p-1) (x:=s) (Or.inl s0.ne')).const_mul p
      convert h' using 1
      rw [show p-1-1 = p-2 by ring]
      ring
    rw [laplacian_radial_normSq F G]
    change 2*(d:ℝ)*(p*s^(p-1)) + 4*s*(p*(p-1)*s^(p-2)) = 0
    have sr : s*s^(p-2) = s^(p-1) := by
      calc
        _ = s^(1:ℝ)*s^(p-2) := by rw [Real.rpow_one]
        _ = s^(1+(p-2)) := (Real.rpow_add s0 1 (p-2)).symm
        _ = _ := by congr 1; ring
    calc
      _ = (2*(d:ℝ)*p)*s^(p-1) + (4*p*(p-1))*(s*s^(p-2)) := by ring
      _ = _ := by rw [sr]; dsimp [p]; ring

theorem sourceFundamentalPotential_harmonicAt {z x : E} (h : x ≠ z) :
    HarmonicAt (sourceFundamentalPotential z) x := by
  refine ⟨(contDiffAt_infty.mp (sourceFundamentalPotential_contDiffAt h) 2),?_⟩
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({z}:Set E)ᶜ from h)] with y hy
  exact sourceFundamentalPotential_laplacian_zero hy

theorem sourceFundamentalPotential_tendsto_at_pole (hd : 2 ≤ d) (z : E) :
    Tendsto (sourceFundamentalPotential z) (𝓝[({z}:Set E)ᶜ] z) atTop := by
  let l := 𝓝[({z}:Set E)ᶜ] z
  let s (x : E) := ‖x-z‖^2
  have cv : Continuous s := (continuous_norm.comp (continuous_id.sub continuous_const)).pow _
  have sl : Tendsto s l (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have e : s z = 0 := by simp [s]
      rw [← e]
      exact cv.continuousAt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
  have logLim := Real.tendsto_log_nhdsGT_zero.comp sl
  by_cases dd : d = 2
  · have T : Tendsto (fun x ↦ -Real.log (s x)) l atTop :=
      tendsto_neg_atTop_iff.mpr logLim
    refine T.congr' (Eventually.of_forall fun x ↦ ?_)
    simp [sourceFundamentalPotential,fundamentalRadialProfile,dd,s]
  · let p : ℝ := 1-(d:ℝ)/2
    have hd' : 2 < d := lt_of_le_of_ne hd (Ne.symm dd)
    have dr : (2:ℝ) < d := by exact_mod_cast hd'
    have neg : p < 0 := by dsimp [p]; linarith
    refine (Real.tendsto_exp_atTop.comp (logLim.atBot_mul_const_of_neg neg)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < s x := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2
    change Real.exp (Real.log (s x)*p) = sourceFundamentalPotential z x
    simp only [sourceFundamentalPotential,fundamentalRadialProfile,if_neg dd]
    exact (Real.rpow_def_of_pos hp p).symm

#print axioms sourceFundamentalPotential_laplacian_zero
#print axioms sourceFundamentalPotential_harmonicAt
#print axioms sourceFundamentalPotential_tendsto_at_pole
end
end WassersteinHarmonicMapUniqueness
