import MathProofs.WassersteinDyadicDepthHarnack
import MathProofs.WassersteinHarmonicLocalContraction
import MathProofs.WassersteinCarlesonGrowthIteration

/-! Boundary Carleson estimate: the dyadic Harnack depth bound and
local growth step contradict boundedness if the value in the cap
is too large relative to a reference corkscrew. -/
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem depth_bound_from_power_envelope {C r δ v β : ℝ}
    (C0 : 0 < C) (r0 : 0 < r) (δ0 : 0 < δ) (v0 : 0 < v) (β0 : 0 < β)
    (h : v ≤ C*(4*r/δ)^β) :
    δ ≤ (4*r)*C^β⁻¹*v^(-β⁻¹) := by
  have h1 : v/C ≤ (4*r/δ)^β := (div_le_iff₀ C0).mpr (by simpa only [mul_comm] using h)
  have I0 : 0 ≤ β⁻¹ := inv_nonneg.mpr β0.le
  have J := Real.rpow_le_rpow (div_nonneg v0.le C0.le) h1 I0
  rw [← Real.rpow_mul (by positivity : 0 ≤ 4*r/δ),mul_inv_cancel₀ β0.ne',Real.rpow_one] at J
  have L0 : 0 < (v/C)^β⁻¹ := Real.rpow_pos_of_pos (div_pos v0 C0) _
  have Q : ((v/C)^β⁻¹)⁻¹ = C^β⁻¹*v^(-β⁻¹) := by
    rw [Real.div_rpow v0.le C0.le,inv_div,div_eq_mul_inv,Real.rpow_neg v0.le]
  rw [mul_assoc,← Q,← div_eq_mul_inv]
  exact (le_div_iff₀ L0).mpr (by
    have H := (le_div_iff₀ δ0).mp J
    simpa only [mul_comm] using H)

set_option maxHeartbeats 2300000 in
theorem bounded_rigid_boundary_carleson {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω) (hn : 2 ≤ d+1) :
    ∃ L > (0:ℝ), ∃ A > 2, ∃ r₀ > (0:ℝ),
      ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∃ p ∈ Ω, dist p y ≤ r/4 ∧
      ∀ {u : E → ℝ},
        ContDiffOn ℝ ∞ u (Ω ∩ ball y (A*r)) →
        HarmonicOnNhd u (Ω ∩ ball y (A*r)) →
        Integrable u volume → (∀ z, 0 ≤ u z) →
        (∃ U : ℝ, ∀ x ∈ Ω ∩ ball y (2*r), u x ≤ U) →
        (∀ z ∈ frontier Ω, dist z y < A*r →
          ∀ ε > (0:ℝ), ∀ᶠ x in 𝓝[Ω ∩ ball y (A*r)] z, u x ≤ ε) →
        ∀ x ∈ Ω, dist x y ≤ r → u x ≤ L*u p := by
  obtain ⟨C,C0,β,β0,B,B1,S,S0,D⟩ := bounded_rigid_dyadic_depth_harnack oΩ bΩ ne ch
  obtain ⟨γ,γ1,T,T0,G⟩ := bounded_rigid_harmonic_local_growth_step oΩ bΩ ch hn
  let a := β⁻¹
  have a0 : 0 < a := inv_pos.mpr β0
  let ρ := γ^(-a)
  have ρ1 : ρ < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt γ1 (neg_lt_zero.mpr a0)
    simpa only [Real.rpow_zero] using h
  let J := 36*C^a
  have J0 : 0 < J := mul_pos (by norm_num) (Real.rpow_pos_of_pos C0 _)
  let L := (J/(1-ρ)+1)^β
  have B0 : 0 < J/(1-ρ)+1 := by
    have hp := sub_pos.mpr ρ1
    positivity
  have L0 : 0 < L := Real.rpow_pos_of_pos B0 _
  let A := max (2*B) 21
  have A2 : 2 < A := (by norm_num : (2:ℝ)<21).trans_le (le_max_right _ _)
  refine ⟨L,L0,A,A2,min (S/2) (T/16),lt_min (by positivity) (by positivity),?_⟩
  intro y hy r hr
  have rS : 2*r < S := by
    have h := hr.2.trans_le (min_le_left (S/2) (T/16))
    linarith
  have rT : 16*r < T := by
    have h := hr.2.trans_le (min_le_right (S/2) (T/16))
    linarith
  obtain ⟨p,hp,py,Db⟩ := D y hy (2*r) ⟨by linarith [hr.1],rS⟩
  refine ⟨p,hp,by linarith,?_⟩
  intro u us uh iu nu ⟨U,Ub⟩ bdy x hx xy
  let V := Ω ∩ ball y (A*r)
  have sV : Ω ∩ ball y (B*(2*r)) ⊆ V := by
    refine inter_subset_inter_right _ (ball_subset_ball ?_)
    have h := mul_le_mul_of_nonneg_right (le_max_left (2*B) 21) hr.1.le
    dsimp [A]
    linarith
  have mean := smooth_harmonic_hasInteriorRadialMean (oΩ.inter isOpen_ball) (us.mono sV) (uh.mono sV)
  have D2 (z : E) (hz : z ∈ Ω) (zy : dist z y ≤ 2*r) :
      u z ≤ (C*(4*r/infDist z Ωᶜ)^β)*u p := by
    have H := Db mean iu nu z hz zy
    simpa only [show 2*(2*r)=4*r by ring] using H
  by_cases zp : u p = 0
  · simpa only [zp,mul_zero] using D2 x hx (xy.trans (by linarith [hr.1]))
  have p0 : 0 < u p := (nu p).lt_of_ne (Ne.symm zp)
  let v (z : E) := u z/u p
  have scale : (J*r)*L^(-a) ≤ r*(1-γ^(-a)) := by
    have e : L^(-a) = (J/(1-ρ)+1)⁻¹ := by
      dsimp [L,a]
      rw [← Real.rpow_mul B0.le,show β*(-β⁻¹) = -1 by field_simp [β0.ne'],Real.rpow_neg_one]
    rw [e]
    change J*r*(J/(1-ρ)+1)⁻¹ ≤ r*(1-ρ)
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ B0).mpr
    have Q : (1-ρ) * (J/(1-ρ)) = J := by field_simp [(sub_pos.mpr ρ1).ne']
    calc
      _ ≤ J*r + r*(1-ρ) := le_add_of_nonneg_right (mul_nonneg hr.1.le (sub_nonneg.mpr ρ1.le))
      _ = _ := by
        rw [show r*(1-ρ)*(J/(1-ρ)+1) = r*((1-ρ)*(J/(1-ρ)))+r*(1-ρ) by ring,Q,mul_comm J r]
  have bounded (z : E) (hz : z ∈ Ω) (zr : dist z y < 2*r) : v z ≤ U/u p :=
    div_le_div_of_nonneg_right (Ub z ⟨hz,zr⟩) p0.le
  have growth (z : E) (hz : z ∈ Ω) (zr : dist z y < 2*r) (vz : L < v z) :
      ∃ w ∈ Ω, dist w z ≤ (J*r)*(v z)^(-a) ∧ γ*v z ≤ v w := by
    obtain ⟨b,hb,δ0,δb⟩ := euclidean_interior_nearest_boundary_depth oΩ ne hz
    let δ := infDist z Ωᶜ
    have δr : δ < 2*r := (infDist_le_dist_of_mem (x:=z) (oΩ.frontier_eq.le hy).2).trans_lt zr
    have by4 : dist b y < 4*r := by
      linarith [dist_triangle b z y,dist_comm b z]
    let s := 8*δ
    have s0 : 0 < s := by dsimp [s]; positivity
    have sT : s < T := by dsimp [s]; linarith
    have sV' : Ω ∩ ball b s ⊆ V := by
      intro w hw
      have H : dist w b < s := hw.2
      have A21 : 21 ≤ A := le_max_right _ _
      have M := mul_le_mul_of_nonneg_right A21 hr.1.le
      exact ⟨hw.1,show dist w y < A*r by dsimp [s] at H; linarith [dist_triangle w b y]⟩
    have bpatch (w : E) (hw : w ∈ frontier Ω) (wb : dist w b ≤ s/2)
        (ε : ℝ) (ε0 : 0 < ε) : ∀ᶠ t in 𝓝[Ω ∩ ball b s] w, u t ≤ ε := by
      have A21 : 21 ≤ A := le_max_right _ _
      have M := mul_le_mul_of_nonneg_right A21 hr.1.le
      have H : dist w y < A*r := by dsimp [s] at wb; linarith [dist_triangle w b y]
      exact (bdy w hw H ε ε0).filter_mono (nhdsWithin_mono _ sV')
    have vz0 : 0 < v z := L0.trans vz
    have uz0 : 0 < u z := (div_pos_iff_of_pos_right p0).mp vz0
    have zr8 : dist z b ≤ s/8 := by dsimp [s]; rw [δb]; linarith
    obtain ⟨w,hw,distw,amp⟩ := G b hb s ⟨s0,sT⟩ (us.mono sV') (uh.mono sV') bpatch z hz zr8 uz0
    have env : v z ≤ C*(4*r/δ)^β := (div_le_iff₀ p0).mpr (D2 z hz zr.le)
    have δbound := depth_bound_from_power_envelope C0 hr.1 δ0 vz0 β0 env
    refine ⟨w,hw.1,distw.trans ?_,?_⟩
    · dsimp [s,J]
      calc
        _ = 9*δ := by ring
        _ ≤ 9*((4*r)*C^a*(v z)^(-a)) := mul_le_mul_of_nonneg_left δbound (by norm_num)
        _ = _ := by ring
    · unfold v
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right amp p0.le
  have result := bounded_values_exclude_local_power_growth hr.1 L0 γ1 a0
    (mul_nonneg J0.le hr.1.le) scale bounded growth x hx xy
  exact (div_le_iff₀ p0).mp result

#print axioms bounded_rigid_boundary_carleson
end
end WassersteinHarmonicMapUniqueness
