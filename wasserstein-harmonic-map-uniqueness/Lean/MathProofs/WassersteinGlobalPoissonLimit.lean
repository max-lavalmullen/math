import MathProofs.WassersteinGlobalSobolevTrace
import MathProofs.WassersteinHarmonicCorrectionLocality

/-! Hausdorff-surface trace assembly and the actual harmonic limit, with
the two harmonic-measure inputs stated explicitly as hypotheses. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "A₀" => (zeroDirichletGraph (Set.univ : Set E))

set_option maxHeartbeats 1600000 in
theorem weak_harmonic_poisson_representation_from_smooth_data {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ Metric.closedBall 0 R)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (weak : ∀ z, weakDirectionalDerivative ℒ Ω z f (directionGrad G z))
    {M : ℝ} (hM : 0 ≤ M) (bf : ∀ᵐ x ∂(ℒ).restrict Ω, ‖f x‖ ≤ M)
    (hm : Ω → Measure E) (ac : ∀ x, hm x ≪ sourceSurface Ω) (fin : ∀ x, IsFiniteMeasure (hm x))
    (smoothRep : ∀ (a : E → ℝ) (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
      (c : zeroDirichletGraph Ω) (v : E → ℝ),
      AmbientHarmonicCorrection (smoothAmbientGraph hs hc) c →
      HarmonicOnNhd v Ω →
      v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift (smoothAmbientGraph hs hc) c).val.1) →
      ∀ x : Ω, v x = ∫ y, a y ∂hm x) :
    ∃ (w : A₀) (c : zeroDirichletGraph Ω) (v b : E → ℝ),
      (⇑w.val.1) =ᵐ[(ℒ).restrict Ω] f ∧ (⇑w.val.2) =ᵐ[(ℒ).restrict Ω] G ∧
      AmbientHarmonicCorrection w c ∧ HarmonicOnNhd v Ω ∧
      v =ᵐ[(ℒ).restrict Ω] (⇑(ambientCorrectedLift w c).val.1) ∧
      Measurable b ∧ (∀ᵐ x ∂sourceSurface Ω, ‖b x‖ ≤ M) ∧
      (∀ x : Ω, v x = ∫ y, b y ∂hm x) ∧
      (∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (s : Finset (frontier Ω)),
        frontier Ω ⊆ (⋃ j ∈ (s : Set (frontier Ω)), (p j).patch) ∧
        ∀ j ∈ s, ∃ q : Lp ℝ 2 (volume.restrict (p j).B),
          (fun x ↦ b ((p j).A (x,(p j).g x))) =ᵐ[volume.restrict (p j).B] (⇑q) ∧
          ChartStripTrace (p j).T (fun z ↦ f ((p j).A (z.1,z.2+(p j).g z.1))) q) := by
  obtain ⟨w,a,hs,hc,p,s,k,b,ew,eg,ba,L,cv,hk,mb,bb,bs,tr⟩ :=
    bounded_weak_global_sobolev_trace oΩ bΩ ch mf mg weak hM bf
  let a₀ (n : ℕ) := smoothAmbientGraph (hs n) (hc n)
  have lim : Tendsto a₀ atTop (𝓝 w) := tendsto_subtype_rng.mpr L
  obtain ⟨c,c₀,v,u,hv,hu,_,H⟩ := ambient_harmonic_corrections_classical_limit oΩ hR sub
    (Nat.zero_lt_succ d) lim
  refine ⟨w,c₀,u,b,ew,eg,hu.1,hu.2.1,hu.2.2,mb,bb,?_,⟨p,s,cv,tr⟩⟩
  refine bounded_surface_limit_representation hm ac fin (fun n ↦ (hs n).continuous.measurable)
    (fun n ↦ Eventually.of_forall (ba n)) hk bs
    (v := fun n (x : Ω) ↦ v n x) (u := fun (x : Ω) ↦ u x)
    (fun n ↦ smoothRep (a n) (hs n) (hc n) (c n) (v n) (hv n).1 (hv n).2.1 (hv n).2.2) ?_
  intro x
  exact (H {x.val} (singleton_subset_iff.mpr x.property) isCompact_singleton).tendsto_at (mem_singleton _)

#print axioms weak_harmonic_poisson_representation_from_smooth_data
end
end WassersteinHarmonicMapUniqueness
