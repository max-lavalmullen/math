import MathProofs.WassersteinGreenCandidate
import MathProofs.WassersteinExteriorCorkscrew

/-! A genuinely harmonic annular barrier from the exterior corkscrew.
Subtracting and scaling the fundamental potential gives the same
scale-independent contraction in the planar and Newtonian cases. -/
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def fundamentalDistanceProfile (n : ℕ) (t : ℝ) : ℝ :=
  if n = 2 then -2*Real.log t else t^(2-(n:ℝ))

theorem fundamentalPotential_eq_distanceProfile {n : ℕ} (p x : SourceEuclidean n) :
    sourceFundamentalPotential p x = fundamentalDistanceProfile n (dist x p) := by
  unfold sourceFundamentalPotential fundamentalRadialProfile fundamentalDistanceProfile
  rw [dist_eq_norm]
  split
  · rw [Real.log_pow]
    norm_num
  · rw [← Real.rpow_natCast ‖x-p‖ 2,← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring

theorem fundamentalDistanceProfile_strictAnti {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    fundamentalDistanceProfile n b < fundamentalDistanceProfile n a := by
  unfold fundamentalDistanceProfile
  split
  · linarith [Real.log_lt_log ha hab]
  · have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    exact Real.rpow_lt_rpow_of_exponent_neg ha hab (by linarith)

def fundamentalDistanceScaling (n : ℕ) (r : ℝ) : ℝ := if n = 2 then 1 else r^(2-(n:ℝ))

theorem fundamentalDistanceScaling_pos (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < fundamentalDistanceScaling n r := by
  unfold fundamentalDistanceScaling
  split
  · norm_num
  · exact Real.rpow_pos_of_pos hr _

theorem fundamentalDistanceProfile_diff_scale (n : ℕ) {r a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    fundamentalDistanceProfile n (r*a)-fundamentalDistanceProfile n (r*b) =
      fundamentalDistanceScaling n r*(fundamentalDistanceProfile n a-fundamentalDistanceProfile n b) := by
  unfold fundamentalDistanceProfile fundamentalDistanceScaling
  by_cases h : n = 2
  · simp only [if_pos h,one_mul]
    rw [Real.log_mul hr.ne' ha.ne',Real.log_mul hr.ne' hb.ne']
    ring
  · simp only [if_neg h,Real.mul_rpow hr.le ha.le,Real.mul_rpow hr.le hb.le]
    ring

variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

set_option maxHeartbeats 1650000 in
theorem bounded_rigid_uniform_harmonic_annular_barrier {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω) (hn : 2 ≤ d+1) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀, ∃ B : E → ℝ,
        ContDiffOn ℝ ∞ B Ω ∧ HarmonicOnNhd B Ω ∧ ContinuousOn B (closure Ω) ∧
        (∀ x ∈ closure Ω, 0 ≤ B x) ∧
        (∀ x ∈ closure Ω, r/2 ≤ dist x y → 1 ≤ B x) ∧
        (∀ x ∈ closure Ω, dist x y ≤ r/8 → B x ≤ ρ) := by
  obtain ⟨a,a0,r₀,r₀0,C⟩ := bounded_rigid_uniform_exterior_corkscrew oΩ bΩ ch
  let θ := min a (1/16)
  have θ0 : 0 < θ := lt_min a0 (by norm_num)
  have θ1 : θ < 1/4 := (min_le_right a _).trans_lt (by norm_num)
  let F := fundamentalDistanceProfile (d+1)
  let ρ := (F θ-F (1/4))/(F θ-F (3/8))
  have num : 0 < F θ-F (1/4) := sub_pos.mpr (fundamentalDistanceProfile_strictAnti hn θ0 θ1)
  have den : 0 < F θ-F (3/8) := sub_pos.mpr (fundamentalDistanceProfile_strictAnti hn θ0 (by linarith))
  have ρ1 : ρ < 1 := by
    apply (div_lt_iff₀ den).mpr
    have e := fundamentalDistanceProfile_strictAnti hn (by norm_num : (0:ℝ)<1/4)
      (by norm_num : (1:ℝ)/4 < 3/8)
    change F (3/8) < F (1/4) at e
    linarith
  refine ⟨ρ,⟨div_pos num den,ρ1⟩,r₀,r₀0,?_⟩
  intro y hy r hr
  obtain ⟨q,qy,qs⟩ := exteriorCorkscrewAt_antitone (C y hy) (min_le_left a (1/16)) le_rfl r hr
  have far (x : E) (hx : x ∈ closure Ω) : θ*r < dist x q := by
    by_contra! h
    exact (qs h).1 hx
  have s0 : 0 < θ*r := mul_pos θ0 hr.1
  have K0 : 0 < F (θ*r)-F ((3/8)*r) := sub_pos.mpr
    (fundamentalDistanceProfile_strictAnti hn s0 (mul_lt_mul_of_pos_right (by linarith) hr.1))
  let K := (F (θ*r)-F ((3/8)*r))⁻¹
  let B (x : E) := K*(F (θ*r)-sourceFundamentalPotential q x)
  have away (x : E) (hx : x ∈ closure Ω) : x ≠ q :=
    dist_pos.mp (s0.trans (far x hx))
  have bs (x : E) (hx : x ∈ closure Ω) : ContDiffAt ℝ ∞ B x :=
    contDiffAt_const.mul (contDiffAt_const.sub (sourceFundamentalPotential_contDiffAt (away x hx)))
  have prop (x : E) : B x = (F (θ*r)-F (dist x q))/(F (θ*r)-F ((3/8)*r)) := by
    unfold B K
    rw [fundamentalPotential_eq_distanceProfile]
    exact (div_eq_inv_mul _ _).symm
  refine ⟨B,fun x hx ↦ (bs x (subset_closure hx)).contDiffWithinAt,?_,
    fun x hx ↦ (bs x hx).continuousAt.continuousWithinAt,?_,?_,?_⟩
  · have C0 : HarmonicOnNhd (fun _ : E ↦ F (θ*r)) Ω :=
      fun x _ ↦ ⟨contDiffAt_const, Eventually.of_forall fun t ↦ by
        change Δ (fun _ : E ↦ F (θ*r)) t = 0
        simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_const_of_ne]⟩
    have P : HarmonicOnNhd (sourceFundamentalPotential q) Ω := fun x hx ↦
      sourceFundamentalPotential_harmonicAt (away x (subset_closure hx))
    have J := (C0.add (P.const_smul (c:=(-1:ℝ)))).const_smul (c:=K)
    have eq : B = K • ((fun _ : E ↦ F (θ*r)) + (-1:ℝ) • sourceFundamentalPotential q) := by
      funext x
      change K*(F (θ*r)-sourceFundamentalPotential q x) = K*(F (θ*r)+(-1)*sourceFundamentalPotential q x)
      ring
    exact eq.symm ▸ J
  · intro x hx
    rw [prop]
    exact div_nonneg (sub_nonneg.mpr (fundamentalDistanceProfile_strictAnti hn s0 (far x hx)).le) K0.le
  · intro x hx rad
    have xx : (3/8)*r ≤ dist x q := by
      linarith [dist_triangle x q y]
    have hh : F (dist x q) ≤ F ((3/8)*r) := by
      rcases xx.eq_or_lt with e|e
      · rw [e]
      · exact (fundamentalDistanceProfile_strictAnti hn (mul_pos (by norm_num : (0:ℝ) < 3/8) hr.1) e).le
    rw [prop]
    apply (le_div_iff₀ K0).mpr
    rw [one_mul]
    linarith
  · intro x hx rad
    have xx : dist x q ≤ (1/4)*r := by
      linarith [dist_triangle x y q, dist_comm y q]
    have hh : F ((1/4)*r) ≤ F (dist x q) := by
      rcases xx.eq_or_lt with e|e
      · rw [e]
      · exact (fundamentalDistanceProfile_strictAnti hn (s0.trans (far x hx)) e).le
    rw [prop]
    apply (div_le_div_of_nonneg_right (sub_le_sub_left hh _) K0.le).trans
    have e₁ : F (θ*r)-F ((1/4)*r) =
        fundamentalDistanceScaling (d+1) r*(F θ-F (1/4)) := by
      rw [mul_comm θ r,mul_comm ((1:ℝ)/4) r]
      exact fundamentalDistanceProfile_diff_scale _ hr.1 θ0 (by norm_num)
    have e₂ : F (θ*r)-F ((3/8)*r) =
        fundamentalDistanceScaling (d+1) r*(F θ-F (3/8)) := by
      rw [mul_comm θ r,mul_comm ((3:ℝ)/8) r]
      exact fundamentalDistanceProfile_diff_scale _ hr.1 θ0 (by norm_num)
    rw [e₁,e₂,mul_div_mul_left _ _ (fundamentalDistanceScaling_pos _ hr.1).ne']

#print axioms bounded_rigid_uniform_harmonic_annular_barrier
end
end WassersteinHarmonicMapUniqueness
