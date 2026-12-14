import MathProofs.WassersteinCanonicalMovingFamilyDensity
import MathProofs.WassersteinFixedRigidFootprint
import MathProofs.WassersteinRigidFootprintShape
import MathProofs.WassersteinSmoothPatchedHarmonicLimit
import MathProofs.WassersteinSmoothSequenceEuclideanFootprint
import MathProofs.WassersteinUniformRigidEpigraphBalls
import MathProofs.WassersteinInnerGreenUniformCap
import MathProofs.WassersteinLipschitzSurfaceFinite
import MathProofs.WassersteinCanonicalLocalHolderBridge

/-! Actual fixed-pole cap assembly from smooth inner charts. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "J" => (Fin d → ℝ)
local notation "ℒX" => (volume : Measure X)

set_option maxHeartbeats 5600000 in
theorem canonical_fixed_pole_surface_L2_reverse_holder
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (conn : IsConnected Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (hd : 2 ≤ d+1) (p : Ω) :
    FixedPoleSurfaceL2ReverseHolder (Ω:=Ω) (ambientHarmonicFiber η p) := by
  classical
  let μ := ambientHarmonicFiber η p
  let σ := sourceSurface Ω
  letI : IsProbabilityMeasure μ := ambientHarmonicFiber_probability η p
  letI : IsFiniteMeasure σ := sourceSurface_finite_of_rigid_lipschitz oΩ bΩ ne ch
  obtain ⟨K,χR,K1,χRp,chart⟩ := uniform_rigid_epigraph_balls oΩ bΩ ch
  obtain ⟨N,N0,rN,rN0,supG⟩ := uniform_inner_green_on_enlarged_fixed_cap oΩ bΩ ne
    conn.isPreconnected ch R0 sub η repη hd p 5
  obtain ⟨_,_,S,S0,rS,rS0,area⟩ := bounded_rigid_sourceSurface_cap_scale oΩ bΩ ch
  obtain ⟨k₀,k₀p,proj⟩ := rigidRellichGraph_projected_volume_le_surface (d:=d)
  obtain ⟨δ,δ0,pδ⟩ := Metric.isOpen_iff.mp oΩ (p:E) p.property
  let Δ := min χR (δ/2)
  have Δ0 : 0 < Δ := lt_min χRp (half_pos δ0)
  let P := rigidPatchFootprintConstant d K
  have P0 : 0 < P := rigidPatchFootprintConstant_pos d K
  let ρ := Δ/(2*P)
  have ρ0 : 0 < ρ := div_pos Δ0 (by positivity)
  let L := euclideanGraphExtensionSlope d K
  let V := 3*((L:ℝ)+2)*64
  let H := V+16*(1+(K:ℝ))+1
  have V0 : 0 < V := by dsimp [V]; positivity
  have H0 : 0 < H := by dsimp [H]; positivity
  let r₀ := min (min rN rS) (min (Δ/H) (ρ/(2*H)))
  have r00 : 0 < r₀ := lt_min (lt_min rN0 rS0) (lt_min (div_pos Δ0 H0) (div_pos ρ0 (by positivity)))
  let A := canonicalSmoothCapBulkConstant (d+1) (L:ℝ)
  let C := (fundamentalFluxConstant (d+1))⁻¹
  let Q := ((C/Real.sqrt k₀)*(Real.sqrt ((A*(((4:ℝ)⁻¹)^3*4^(d+1)))*S)*N))
  have A0 : 0 < A := canonicalSmoothCapBulkConstant_pos _ _
  have C0 : 0 < C := inv_pos.mpr (fundamentalFluxConstant_pos hd)
  have Q0 : 0 < Q := by dsimp only [Q]; positivity
  refine ⟨Q,Q0,r₀,r00,?_⟩
  intro y hy r hr
  have ⟨r0,rR⟩ := hr
  have rN' := rR.trans_le ((min_le_left (min rN rS) _).trans (min_le_left _ _))
  have rS' := rR.trans_le ((min_le_left (min rN rS) _).trans (min_le_right _ _))
  have rΔ : r < Δ/H := rR.trans_le ((min_le_right (min rN rS) _).trans (min_le_left _ _))
  have rρ : r < ρ/(2*H) := rR.trans_le ((min_le_right (min rN rS) _).trans (min_le_right _ _))
  have HR : H*r < Δ := by
    have h := (lt_div_iff₀ H0).mp rΔ
    rwa [mul_comm] at h
  have HP : H*r < ρ/2 := by
    apply (lt_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mpr
    have h := (lt_div_iff₀ (show 0 < 2*H by positivity)).mp rρ
    nlinarith only [h]
  have Hb : 32 ≤ H := by dsimp [H,V]; linarith [L.coe_nonneg,K.coe_nonneg]
  have H16 : 16 ≤ H := by linarith only [Hb]
  have HV : V+1 ≤ H := by dsimp [H]; linarith [K.coe_nonneg]
  have HK : 16*(1+(K:ℝ)) ≤ H := by dsimp [H]; linarith only [V0]
  have rWide : 32*r < Δ := (mul_le_mul_of_nonneg_right Hb r0.le).trans_lt HR
  have rChart : V*r+r < Δ := by
    have u := (mul_le_mul_of_nonneg_right HV r0.le).trans_lt HR
    linarith only [u]
  have rFoot : V*r ≤ ρ/2 := ((mul_le_mul_of_nonneg_right (show V ≤ H by linarith only [HV]) r0.le).trans_lt HP).le
  have rBase : 16*r ≤ ρ/2 := ((mul_le_mul_of_nonneg_right H16 r0.le).trans_lt HP).le
  have yout : y ∉ Ω := (oΩ.frontier_eq.le hy).2
  have yδ : δ ≤ dist (p:E) y := by
    by_contra! h
    exact yout (pδ (show dist y (p:E) < δ by rwa [dist_comm]))
  let U := ball y Δ
  have pU : (p:E) ∉ U := fun h => (not_lt_of_ge yδ)
    ((show dist (p:E) y < Δ from h).trans_le ((min_le_right _ _).trans (half_le_self δ0.le)))
  obtain ⟨i,T,a,g,gl,e⟩ := chart y hy
  have Usub : U ⊆ ball y χR := ball_subset_ball (min_le_left _ _)
  have loc : Ω ∩ U = sobRigidEpigraph i T a g ∩ U := by
    ext z
    constructor
    · rintro ⟨m,h⟩
      exact ⟨(show z ∈ sobRigidEpigraph i T a g ∩ ball y χR from e ▸ ⟨m,Usub h⟩).1,h⟩
    · rintro ⟨m,h⟩
      exact ⟨(show z ∈ Ω ∩ ball y χR from e.symm ▸ ⟨m,Usub h⟩).1,h⟩
  let c₀ := ((sobRigidChart i T a).symm y).1
  let x₀ := coordinateToEuclidean d c₀
  let gE := g ∘ (WithLp.ofLp : X → J)
  let F := rigidRellichGraph i T a gE
  obtain ⟨cent,hgraph,limF⟩ := fixed_rigid_graph_footprint oΩ hy Δ0 i T a gl loc
  obtain ⟨D,b,Lp,pD,κ,props,mono,mark,smb,tb,shapeW,weak⟩ :=
    exists_smooth_patched_harmonic_weak_approximation i T a oΩ isOpen_ball bΩ conn ch R0 sub hd
      gl loc η repη p pU c₀ ρ0 hgraph
  letI : ∀ j, IsMarkovKernel (κ j) := fun j => (mark j).1
  have oD (j : ℕ) := (props j).1
  have DΩ (j : ℕ) := (props j).2.1
  have bD (j : ℕ) := (props j).2.2.1
  have conD (j : ℕ) := (props j).2.2.2.1
  have chD (j : ℕ) := (props j).2.2.2.2
  have neD (j : ℕ) : (D j)ᶜ.Nonempty := ne.mono (compl_subset_compl.mpr (DΩ j))
  obtain ⟨s',s'0,s'inc⟩ := Metric.isOpen_iff.mp (oD 0) (p:E) (pD 0)
  let s := min (s'/2) (δ/4)
  have s0 : 0 < s := lt_min (half_pos s'0) (by positivity)
  have sδ : s ≤ δ/4 := min_le_right _ _
  have inside (j : ℕ) : closedBall (p:E) s ⊆ D j :=
    ((closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self s'0))).trans s'inc).trans (mono (Nat.zero_le j))
  have sep : Disjoint U (closedBall (p:E) s) := by
    refine disjoint_left.mpr fun z zu zp => ?_
    have hΔ : Δ ≤ δ/2 := min_le_right _ _
    have hz : dist z y < Δ := zu
    have zp' : dist (p:E) z ≤ s := by rw [dist_comm]; exact zp
    linarith only [dist_triangle (p:E) z y,yδ,hΔ,hz,zp',sδ,δ0]
  obtain ⟨h,M,hs,he,hl⟩ := smooth_sequence_euclidean_footprint i T a
    (fun j => (smb j).1) (fun j => (smb j).2) tb x₀ (half_pos ρ0)
  let Fj j := rigidRellichGraph i T a (h j)
  have ty : Tendsto (fun j => Fj j x₀) atTop (𝓝 y) := by
    rw [← cent]
    exact hl x₀ (mem_closedBall_self (half_pos ρ0).le)
  have good : ∀ᶠ j in atTop,
      (∀ z ∈ ball (Fj j x₀) (3*((L:ℝ)+2)*(64*r)),
        z ∈ D j ↔ z ∈ (sobRigidHomeomorph T a) '' rellichSmoothEpigraph i (h j)) ∧
      Disjoint (ball (Fj j x₀) (3*((L:ℝ)+2)*(64*r))) (closedBall (p:E) s) := by
    filter_upwards [Metric.tendsto_nhds.mp ty r r0] with j dj
    let w := Fj j x₀
    have ctr : rigidRellichProjection i T a w = x₀ := rigidRellichProjection_graph i T a _ _
    have wU : closedBall w (V*r) ⊆ U := by
      intro z hz
      exact (dist_triangle z w y).trans_lt (by linarith only [show dist z w ≤ V*r from hz,dj,rChart])
    obtain ⟨g',_,eq',loc'⟩ := shapeW j
    have eqh : EqOn (h j) (g' ∘ (WithLp.ofLp : X → J)) (closedBall x₀ (V*r)) := by
      intro x hx
      have hx' : x ∈ closedBall x₀ (ρ/2) := closedBall_subset_closedBall rFoot hx
      have ofeq : WithLp.ofLp x₀ = c₀ := rfl
      have ofD := (coordOfLp_one_lipschitz (d:=d)).dist_le_mul x x₀
      rw [ofeq,NNReal.coe_one,one_mul] at ofD
      have hco : WithLp.ofLp x ∈ closedBall c₀ (ρ/2) := ofD.trans hx'
      exact (he j hx').trans (loc' _ hco).symm
    have eqz : ∀ z ∈ closedBall w (V*r), z ∈ D j ↔ z ∈ (sobRigidHomeomorph T a) '' rellichSmoothEpigraph i (h j) :=
      rigid_smooth_patch_from_coordinate_agreement i T a ctr eq' wU eqh
    have eR : 3*((L:ℝ)+2)*(64*r) = V*r := by dsimp [V]; ring
    rw [eR]
    exact ⟨fun z hz => eqz z (ball_subset_closedBall hz),sep.mono_left (ball_subset_closedBall.trans wU)⟩
  have Bsup (j : ℕ) (z : E) (hz : z ∈ D j ∩ closedBall y (32*r)) :
      ‖canonicalGreenCandidate (oD j) (κ j) ⟨p,pD j⟩ z‖ ≤ N*r^(2-((d+1:ℕ):ℝ))*μ.real (closedBall y r) := by
    have nz : z ∉ ({(p:E)} : Set E) := by
      intro ee
      have eq : z = (p:E) := mem_singleton_iff.mp ee
      exact pU (eq ▸ (closedBall_subset_ball rWide hz.2))
    exact supG y hy r ⟨r0,rN'⟩ (oD j) (conD j).isPreconnected (DΩ j) (chD j) (κ j)
      (mark j).2 (pD j) z ⟨⟨hz.1,nz⟩,by norm_num; exact hz.2⟩
  obtain ⟨_,_,hc⟩ := rellich_nested_cap_cutoffs (d:=d+1)
  obtain ⟨χ,_,χs,_,χc,_,χb,χone,χsub,_,_,_⟩ := hc y r0
  have χp : (p:E) ∉ tsupport χ := fun hx =>
    pU (ball_subset_ball (show 2*r ≤ Δ by linarith only [rWide,r0]) (χsub hx))
  have Flim (x : X) (hx : x ∈ closedBall x₀ (16*r)) :
      Tendsto (fun j => Fj j x) atTop (𝓝 (F x)) := hl x (closedBall_subset_closedBall rBase hx)
  have front : F '' closedBall x₀ (16*r) ⊆ frontier Ω := by
    rintro z ⟨x,hx,rfl⟩
    apply limF x
    have m : dist x x₀ ≤ 16*r := hx
    have Hk0 : 0 < 1+(K:ℝ) := by positivity
    apply (lt_div_iff₀ Hk0).mpr
    have d := mul_le_mul_of_nonneg_right HK r0.le
    have n := mul_le_mul_of_nonneg_right m Hk0.le
    nlinarith only [d,n,HR]
  have σdom : k₀ • (((ℒX).restrict (closedBall x₀ (16*r))).map F) ≤ σ.restrict univ := by
    rw [Measure.restrict_univ]
    exact proj i T a gE (gl.continuous.comp (coordOfLp_one_lipschitz (d:=d)).continuous)
      (closedBall x₀ (16*r)) (frontier Ω) front
  have ar := (area y hy r ⟨r0,rS'⟩).2
  have ar' : σ.real (closedBall y r) ≤ S*r^(((d+1:ℕ):ℝ)-1) := by
    rw [show (((d+1:ℕ):ℝ)-1) = (d:ℝ) by push_cast; ring,Real.rpow_natCast]
    exact ar
  haveI : ∀ j, IsProbabilityMeasure (ambientHarmonicFiber (κ j) ⟨p,pD j⟩) :=
    fun j => ambientHarmonicFiber_probability _ _
  letI : IsFiniteMeasure (cutoffBoundaryMeasure μ χ) := isFiniteMeasure_of_le μ
    (cutoffBoundaryMeasure_le (fun x => (χb x).2))
  exact canonical_closed_cap_density_of_rigid_moving_family oD bD neD chD R0 (fun j => (DΩ j).trans sub)
    κ (fun j => (mark j).2) hd p pD s0 inside i T a h (fun j => (hs j).1) (fun j => (hs j).2.1) M
    (fun j => (hs j).2.2) x₀ r0 ty good μ σ N0.le S0.le Bsup ar'
    (gl.continuous.comp (coordOfLp_one_lipschitz (d:=d)).continuous) Flim χs χc χb
    (χsub.trans ball_subset_closedBall) χone (subset_univ _) k₀p σdom (weak χ χs χc χb χp)

#print axioms canonical_fixed_pole_surface_L2_reverse_holder
end
end WassersteinHarmonicMapUniqueness
