import MathProofs.WassersteinTwoSidedGraphTrace
import MathProofs.WassersteinDiskSurfaceEndpoint

/-! A global weak identity for the difference of second moments, obtained
when the two boundary fluxes cancel, is sufficient for the actual disk
kinetic comparison. The scalar trace is derived, not assumed. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 650000
local notation "E" => SourceEuclidean 2
local notation "Ω" => (Metric.ball (0:E) 1)
local notation "X" => (Fin 1 → ℝ)
local notation "B" => diskCollarBase
local notation "T" => diskCoordinatesToEuclidean
local notation "D" => (T ⁻¹' Ω)
local notation "I" => (Ioc (0:ℝ) (1/4))
local notation "ℒ" => (volume : Measure E)
local notation "Λ" => (Measure.prod (volume : Measure X) (volume : Measure ℝ))

theorem diskPlaque_reflected_outside (k : Fin 2 × Bool) {x : X} (hx : x ∈ B)
    {t : ℝ} (ht : 0 < t) : diskCollarChart k.1 k.2 (x,diskCollarEdge x-t) ∉ Ω := by
  intro hy
  have n : ‖diskCollarChart k.1 k.2 (x,diskCollarEdge x-t)‖ < 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using hy
  have N := diskCollarChart_norm k.1 k.2 x (diskCollarEdge x-t)
  let u := Real.sqrt (1-(x 0)^2)
  have xB : (x 0)^2 < (3:ℝ)/4 := hx
  have U := Real.sq_sqrt (show 0 ≤ 1-(x 0)^2 by linarith)
  change u^2 = 1-(x 0)^2 at U
  change ‖diskCollarChart k.1 k.2 (x,diskCollarEdge x-t)‖^2 =
    (x 0)^2 + (-u-t)^2 at N
  have v := pow_lt_pow_left₀ n (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [N,one_pow] at v
  have up : 0 ≤ u := Real.sqrt_nonneg _
  nlinarith [mul_nonneg up ht.le,sq_nonneg t]

theorem disk_global_weak_exterior_zero_inward {f : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ) (h : globalWeakGradient f G)
    (out : ∀ x ∉ Ω, f x = 0) (k : Fin 2 × Bool) :
    ∀ᵐ x ∂(volume : Measure X).restrict B, ∃ v : ℝ → ℝ, ContinuousOn v (Ici 0) ∧ v 0 = 0 ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I, f (diskCollarInward k (x,t)) = v t := by
  have fc : HasCompactSupport f := by
    apply (isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra! nx
    exact hx (out x (fun hy ↦ nx (Metric.ball_subset_closedBall hy)))
  let a : zeroDirichletGraph (Set.univ : Set E) :=
    ⟨(mf.toLp f,mG.toLp G),ambient_graph_mem_of_compact_global_weak mf mG fc h⟩
  have eq : a.val.1 =ᵐ[ℒ] f := mf.coeFn_toLp
  let A (z : X × ℝ) := diskCollarChart k.1 k.2 z
  have Ap : MeasurePreserving A Λ ℒ := diskCollarChart_preserving k.1 k.2
  let R (z : X × ℝ) := (z.1,-z.2)
  have Rp : MeasurePreserving R Λ Λ :=
    (MeasurePreserving.id (volume : Measure X)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hp : MeasurePreserving (diskCollarInward k ∘ R) Λ ℒ :=
    (diskCollarInward_preserving k).comp Rp
  have hz : ∀ᵐ z ∂(Λ).restrict (B ×ˢ I), a.val.1 (A (z.1,diskCollarEdge z.1-z.2)) = 0 := by
    filter_upwards [ae_mono Measure.restrict_le_self (hp.quasiMeasurePreserving.ae eq),
      ae_restrict_mem (μ:=Λ) (diskCollarBase_measurable.prod measurableSet_Ioc)]
      with z e hz
    have Q : (diskCollarInward k ∘ R) z = A (z.1,diskCollarEdge z.1-z.2) := by
      rw [Function.comp_apply,diskCollarInward_apply]
      change diskCollarChart k.1 k.2 (z.1,-z.2+diskCollarEdge z.1) =
        diskCollarChart k.1 k.2 (z.1,diskCollarEdge z.1-z.2)
      rw [show -z.2+diskCollarEdge z.1 = diskCollarEdge z.1-z.2 by ring]
    rw [Q] at e
    exact e.trans (out _ (diskPlaque_reflected_outside k hz.1 hz.2.1))
  have q := ambient_graph_zero_trace_of_reflected_zero a Ap (diskCollarChart_line k.1 k.2)
    diskCollarEdge_measurable diskCollarBase_measurable (by norm_num : (0:ℝ) < 1/4) hz
  have e : ∀ᵐ z ∂(Λ).restrict (B ×ˢ I), a.val.1 (diskCollarInward k z) = f (diskCollarInward k z) :=
    ae_mono Measure.restrict_le_self ((diskCollarInward_preserving k).quasiMeasurePreserving.ae eq)
  rw [← Measure.prod_restrict] at e
  filter_upwards [q,ae_ae_of_ae_prod e] with x ⟨v,vc,v0,ve⟩ ex
  refine ⟨v,vc,v0,?_⟩
  have sub : I ⊆ Ici (0:ℝ) := fun _ ht ↦ ht.1.le
  filter_upwards [ae_mono (Measure.restrict_mono_set _ sub) ve,ex] with t hv ht
  rw [diskCollarInward_apply] at ht ⊢
  exact ht.symm.trans hv

def diskSecondMomentDifference (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2))
    (j : Fin 2) : E → ℝ :=
  (Ω).indicator (fun x ↦ (coordinateRMS (κ ((T).symm x)) j)^2-(p.component j x)^2)

def DiskSecondMomentBoundaryCancellation (p : SingularDiskScalarPair)
    (κ : Kernel (Coord 2) (Coord 2)) : Prop :=
  ∀ j : Fin 2, ∃ G : E → E, MemLp (diskSecondMomentDifference p κ j) 2 ℒ ∧
    MemLp G 2 ℒ ∧ globalWeakGradient (diskSecondMomentDifference p κ j) G

theorem diskProjectedEndpoint_of_secondMomentBoundaryCancellation (p : SingularDiskScalarPair)
    (κ : Kernel (Coord 2) (Coord 2)) (h : DiskSecondMomentBoundaryCancellation p κ) (j : Fin 2) :
    DiskProjectedEndpoint p κ j := by
  intro k
  obtain ⟨G,mf,mG,weak⟩ := h j
  have out (y : E) (hy : y ∉ Ω) : diskSecondMomentDifference p κ j y = 0 :=
    indicator_of_notMem hy _
  filter_upwards [disk_global_weak_exterior_zero_inward mf mG weak out k,
    ae_restrict_mem (μ:=volume) diskCollarBase_measurable] with x ⟨v,cv,v0,ve⟩ hx
  let f (t : ℝ) := p.component j (diskCollarInward k (x,t))
  let P (t : ℝ) := Real.sqrt (v t+(f t)^2)
  refine ⟨P,?_,?_⟩
  · filter_upwards [ve,ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet I)] with t eq ht
    have hi : diskCollarInward k (x,t) ∈ Ω := by
      rw [diskCollarInward_apply]
      exact diskCollarChart_inward k.1 k.2 hx ht
    rw [diskSecondMomentDifference,indicator_of_mem hi] at eq
    change Real.sqrt (v t + (p.component j (diskCollarInward k (x,t)))^2) =
      coordinateRMS (κ ((T).symm (diskCollarInward k (x,t)))) j
    rw [← eq,sub_add_cancel,Real.sqrt_sq]
    exact Real.sqrt_nonneg _
  · have kC := diskCollarInward_tendsto_closed k hx
    have pc : ContinuousOn (p.component j) (Metric.closedBall (0:E) 1) := by
      unfold SingularDiskScalarPair.component
      split_ifs
      · exact p.cu
      · exact p.cv
    have endc : diskCollarInward k (x,0) ∈ Metric.closedBall (0:E) 1 :=
      Metric.sphere_subset_closedBall
        (Metric.frontier_ball_subset_sphere (diskCollarInward_endpoint_frontier k hx))
    have fc : Tendsto f (𝓝[I] 0) (𝓝 (f 0)) := (pc _ endc).tendsto.comp kC
    have vc := ((cv 0 (show (0:ℝ) ∈ Ici 0 by simp)).mono (fun t (ht : t ∈ I) ↦ Set.mem_Ici.mpr ht.1.le)).tendsto
    have l := (Real.continuous_sqrt.tendsto (v 0+(f 0)^2)).comp (vc.add (fc.pow 2))
    have f₀ : 0 ≤ f 0 := by
      change 0 ≤ (p.component j) _
      unfold SingularDiskScalarPair.component
      split_ifs
      · exact (p.bounded _).1.1
      · exact (p.bounded _).2.1
    simpa only [Function.comp_apply,v0,zero_add,Real.sqrt_sq f₀,P,f] using l

theorem SingularDiskScalarPair.kinetic_ge_of_secondMomentBoundaryCancellation
    (p : SingularDiskScalarPair) (κ : Kernel (Coord 2) (Coord 2)) [IsMarkovKernel κ]
    (cs : ∀ x, κ x unitTargetSquareᶜ = 0) (h : DiskSecondMomentBoundaryCancellation p κ)
    (neg : Bool) :
    dirichletEnergy D (antipodalKernel (p.coordAtom neg) (p.coordAtom_measurable neg)) ≤ dirichletEnergy D κ :=
  p.kinetic_ge_of_projected_endpoint_criterion κ cs
    (fun j _ _ _ ↦ diskProjectedEndpoint_of_secondMomentBoundaryCancellation p κ h j) neg

#print axioms diskPlaque_reflected_outside
#print axioms disk_global_weak_exterior_zero_inward
#print axioms diskProjectedEndpoint_of_secondMomentBoundaryCancellation
#print axioms SingularDiskScalarPair.kinetic_ge_of_secondMomentBoundaryCancellation
end
end WassersteinHarmonicMapUniqueness
