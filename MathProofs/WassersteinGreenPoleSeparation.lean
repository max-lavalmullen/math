import MathProofs.WassersteinPlanarGreenBound
import MathProofs.WassersteinGreenCapUpper

/-! Green upper normalization on an interior sphere about its pole,
with a radius proportional to the boundary scale. The planar comparison
uses the exterior corkscrew, so it has no log r loss. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
local notation "P" => SourceEuclidean 2

set_option maxHeartbeats 1650000 in
theorem planarGreenCandidate_uniform_separation_bound {Ω : Set P} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    {α : ℝ} (α0 : 0 < α) :
    ∃ K > (0:ℝ), ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ p x : Ω, dist (p:P) y ≤ r/2 → α*r ≤ dist (x:P) p →
        canonicalGreenCandidate oΩ κ p (x:P) ≤ K := by
  classical
  obtain ⟨θ,θ0,r₀,r₀0,C⟩ := bounded_rigid_uniform_exterior_corkscrew oΩ bΩ ch
  let B := 2*Real.log (1+θ⁻¹)
  have B0 : 0 < B := mul_pos (by norm_num) (Real.log_pos (by linarith [inv_pos.mpr θ0]))
  let K := 1+α⁻¹
  have K1 : 1 < K := by dsimp [K]; linarith [inv_pos.mpr α0]
  refine ⟨B+2*Real.log K,by linarith [Real.log_pos K1],r₀,r₀0,?_⟩
  intro y hy r hr p x py xy
  obtain ⟨q,qy,qout⟩ := C y hy r hr
  have qcl : q ∉ closure Ω := (qout (mem_closedBall_self (mul_nonneg θ0.le hr.1.le))).1
  have sep (z : P) (hz : z ∈ closure Ω) : θ*r < dist z q := by
    by_contra! h
    exact (qout h).1 hz
  have pq : dist (p:P) q ≤ r := by linarith [dist_triangle (p:P) y q, dist_comm y q, hr.1]
  let F := fundamentalBoundaryData oΩ p
  let v := harmonicBorelExtension κ (⇑F)
  let Q := sourceFundamentalPotential q
  let u (z : P) := Q z-v z-B
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  have vs : ContDiffOn ℝ ∞ v Ω := harmonicBorelExtension_smooth oΩ hR sub (by decide : 0 < 2)
    κ rep F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm
  have Cs : ContDiffOn ℝ ∞ Q Ω := by
    intro z hz
    have h : z ≠ q := fun e ↦ qcl (subset_closure (e ▸ hz))
    exact (sourceFundamentalPotential_contDiffAt h).contDiffWithinAt
  have Ch : HarmonicOnNhd Q Ω := fun z hz ↦
    sourceFundamentalPotential_harmonicAt (fun e ↦ qcl (subset_closure (e ▸ hz)))
  obtain ⟨vh,vb⟩ := canonical_rigid_classical_continuous_dirichlet.{0} oΩ bΩ ch hR sub κ rep F
  have us : ContDiffOn ℝ ∞ u Ω := (Cs.sub vs).sub contDiffOn_const
  have uh : HarmonicOnNhd u Ω := by
    have hc : HarmonicOnNhd (fun _ : P ↦ -B) Ω :=
      fun z _ ↦ ⟨contDiffAt_const, Eventually.of_forall fun t ↦ by
        change Δ (fun _ : P ↦ -B) t = 0
        simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_const_of_ne]⟩
    have hh := (Ch.add (vh.const_smul (c:=(-1:ℝ)))).add hc
    have he : u = Q + (-1:ℝ) • v + (fun _ : P ↦ -B) := by
      funext z
      change Q z-v z-B = Q z+(-1)*v z+-B
      ring
    exact he.symm ▸ hh
  have bound (z : P) (hz : z ∈ frontier Ω) : Q z - sourceFundamentalPotential (p:P) z ≤ B := by
    have hq : z ≠ q := fun e ↦ qcl (e ▸ frontier_subset_closure hz)
    have hp := source_pole_ne_boundary oΩ p ⟨z,hz⟩
    have dQ := sep z (frontier_subset_closure hz)
    have I : dist z (p:P) ≤ (1+θ⁻¹)*dist z q := by
      have T := dist_triangle z q (p:P)
      rw [dist_comm q (p:P)] at T
      have J : r ≤ θ⁻¹*dist z q := by
        rw [inv_mul_eq_div,le_div_iff₀ θ0,mul_comm]
        exact dQ.le
      calc
        _ ≤ dist z q + dist (p:P) q := T
        _ ≤ dist z q + θ⁻¹*dist z q := add_le_add_left (pq.trans J) _
        _ = _ := by ring
    exact planar_fundamental_difference_le_log_ratio hq hp I
  have Lim (z : P) (hz : z ∈ frontier Ω) (ε : ℝ) (εp : 0 < ε) :
      ∀ᶠ t in 𝓝[Ω] z, u t ≤ ε := by
    let a (t : P) : Ω := if ht : t ∈ Ω then ⟨t,ht⟩ else p
    have ae : (fun t ↦ (a t:P)) =ᶠ[𝓝[Ω] z] fun t ↦ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [a,ht]
    have T : Tendsto (fun t : P ↦ t) (𝓝[Ω] z) (𝓝 z) := nhdsWithin_le_nhds
    have vlim := (vb ⟨z,hz⟩ a (T.congr' ae.symm)).congr' 
      (ae.mono fun t ht ↦ congrArg v ht)
    have qlim : Tendsto Q (𝓝[Ω] z) (𝓝 (Q z)) :=
      (sourceFundamentalPotential_contDiffAt (x:=z) (z:=q)
        (fun e ↦ qcl (e ▸ frontier_subset_closure hz))).continuousAt.mono_left nhdsWithin_le_nhds
    have ulim : Tendsto u (𝓝[Ω] z) (𝓝 (Q z - sourceFundamentalPotential (p:P) z-B)) :=
      (qlim.sub vlim).sub tendsto_const_nhds
    have ev : ∀ᶠ t in 𝓝[Ω] z, u t < ε :=
      ulim (Iio_mem_nhds ((sub_nonpos.mpr (bound z hz)).trans_lt εp))
    exact ev.mono fun _ h ↦ h.le
  have un := smooth_harmonic_nonpositive_of_boundary_limsup oΩ bΩ.isCompact_closure
    (fun h ↦ qcl (subset_closure (h ▸ mem_univ _))) us uh Lim (x:P) x.property
  have xp : (x:P) ≠ (p:P) := dist_pos.mp ((mul_pos α0 hr.1).trans_le xy)
  have xq : (x:P) ≠ q := fun e ↦ qcl (subset_closure (e ▸ x.property))
  have dp : r ≤ α⁻¹ * dist (x:P) p := by
    rw [inv_mul_eq_div,le_div_iff₀ α0,mul_comm]
    exact xy
  have rel : dist (x:P) q ≤ K*dist (x:P) p := by
    calc
      _ ≤ dist (x:P) p + dist (p:P) q := dist_triangle _ _ _
      _ ≤ dist (x:P) p + α⁻¹*dist (x:P) p := add_le_add_left (pq.trans dp) _
      _ = _ := by dsimp [K]; ring
  have H := planar_fundamental_difference_le_log_ratio xp xq rel
  change Q x-v x-B ≤ 0 at un
  change sourceFundamentalPotential (p:P) x-v x ≤ B+2*Real.log K
  change sourceFundamentalPotential (p:P) x-Q x ≤ 2*Real.log K at H
  linarith

variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)

theorem canonicalGreenCandidate_separation_bound {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) {α : ℝ} (α0 : 0 < α) :
    ∃ B > (0:ℝ), ∃ r₀ > 0, ∀ y ∈ frontier Ω, ∀ r ∈ Ioo 0 r₀,
      ∀ a x : Ω, dist (a:E) y ≤ r/2 → α*r ≤ dist (x:E) a →
        canonicalGreenCandidate oΩ κ a (x:E) ≤ B*r^(2-((d+1:ℕ):ℝ)) := by
  by_cases he : d = 1
  · subst d
    obtain ⟨B,B0,r₀,r0,H⟩ := planarGreenCandidate_uniform_separation_bound oΩ bΩ ch hR sub κ rep α0
    refine ⟨B,B0,r₀,r0,?_⟩
    intro y hy r hr a x ay ax
    simpa only [show (2:ℝ)-((1+1:ℕ):ℝ) = 0 by norm_num,Real.rpow_zero,mul_one] using H y hy r hr a x ay ax
  · have hn : 2 < d+1 := by omega
    have hnR : (2:ℝ) < ((d+1:ℕ):ℝ) := by exact_mod_cast hn
    let q : ℝ := 2-((d+1:ℕ):ℝ)
    refine ⟨α^q,Real.rpow_pos_of_pos α0 _,1,zero_lt_one,?_⟩
    intro y hy r hr a x ay ax
    have H := canonicalGreenCandidate_le_newtonian oΩ κ a x hn
    have S : (α*r)^q = α^q*r^q := Real.mul_rpow α0.le hr.1.le
    have J : ‖(x:E)-a‖^q ≤ (α*r)^q :=
      Real.rpow_le_rpow_of_exponent_nonpos (mul_pos α0 hr.1) (by rwa [← dist_eq_norm]) (by dsimp [q]; linarith)
    exact (H.trans J).trans_eq S

#print axioms planarGreenCandidate_uniform_separation_bound
#print axioms canonicalGreenCandidate_separation_bound
end
end WassersteinHarmonicMapUniqueness
