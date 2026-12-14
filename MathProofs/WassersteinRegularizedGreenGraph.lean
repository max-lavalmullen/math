import MathProofs.WassersteinFundamentalRegularization
import MathProofs.WassersteinGreenCandidate

/-! The regularized Green potential is represented by an actual
zero-Dirichlet Sobolev graph element. Its weak Laplacian is exactly the
normalized smooth source centered at the pole. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

def canonicalRegularizedGreen {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) (p : Ω) (r : ℝ) (x : E) : ℝ :=
  regularizedFundamentalPotential (p:E) r x -
    harmonicBorelExtension κ (⇑(fundamentalBoundaryData oΩ p)) x

theorem canonicalRegularizedGreen_agrees {Ω : Set E} (oΩ : IsOpen Ω)
    (κ : Kernel Ω (frontier Ω)) (p : Ω) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : r < dist x (p:E)) :
    canonicalRegularizedGreen oΩ κ p r x = canonicalGreenCandidate oΩ κ p x := by
  unfold canonicalRegularizedGreen canonicalGreenCandidate
  rw [regularizedFundamentalPotential_eq_off_closedBall _ hr hx]

set_option maxHeartbeats 1700000 in
theorem canonicalRegularizedGreen_zeroDirichletGraph {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {r : ℝ} (hr : 0 < r) (pball : closedBall (p:E) r ⊆ Ω) :
    ∃ b : zeroDirichletGraph Ω,
      (⇑b.val.1) =ᵐ[(ℒ).restrict Ω] canonicalRegularizedGreen oΩ κ p r ∧
      ∀ t : zeroDirichletGraph Ω,
        inner ℝ b.val.2 t.val.2 = fundamentalFluxConstant (d+1) *
          (∫ x : E, normalizedRadialDensity (p:E) r x*t.val.1 x ∂ℒ) := by
  classical
  let F := fundamentalBoundaryData oΩ p
  let g := regularizedFundamentalPotential (p:E) r
  obtain ⟨χ,χs,χc,χ1⟩ := compact_set_ambient_cutoff (isCompact_closedBall (0:E) (R+1))
  let w (x : E) := χ x*g x
  have ws : ContDiff ℝ ∞ w := χs.mul (regularizedFundamentalPotential_smooth hd _ hr)
  have wc : HasCompactSupport w := χc.mul_right
  have W (x : E) (hx : x ∈ closedBall (0:E) (R+1)) : w x = g x := by simp [w,χ1 x hx]
  have WΩ (x : E) (hx : x ∈ Ω) : w x = g x :=
    W x (closedBall_subset_closedBall (by linarith) (sub hx))
  let a := smoothAmbientGraph ws wc
  obtain ⟨c,cc,_⟩ := euclidean_harmonic_correction hR sub (Nat.succ_pos d) a.val.2
  have H : AmbientHarmonicCorrection a c := fun t ↦ by simpa only [L2.inner_def] using cc t
  obtain ⟨v,vh,ve,_⟩ := ambient_harmonic_correction_classical oΩ H
  have tr : SmoothDirichletTrace Ω F v := by
    refine ⟨w,ws,wc,c,fun y ↦ ?_,H,vh,ve⟩
    have yC := closure_minimal sub isClosed_closedBall (frontier_subset_closure y.property)
    have yR : (y:E) ∈ closedBall (0:E) (R+1) := closedBall_subset_closedBall (by linarith) yC
    have notΩ : (y:E) ∉ Ω := (oΩ.frontier_eq.le y.property).2
    have distp : r < dist (y:E) p := lt_of_not_ge (fun lt ↦ notΩ (pball lt))
    change sourceFundamentalPotential (p:E) (y:E) = w y
    rw [W y yR]
    exact (regularizedFundamentalPotential_eq_off_closedBall _ hr distp).symm
  have gv (x : Ω) : harmonicBorelExtension κ (⇑F) (x:E) = v x :=
    (show harmonicBorelExtension κ (⇑F) (x:E) = ∫ z, F z ∂κ x from dif_pos x.property).trans
      (rep x F v tr)
  let b : zeroDirichletGraph Ω := -c
  have aVal : (⇑a.val.1) =ᵐ[ℒ] w := (smooth_test_l2 ws wc).coeFn_toLp
  have vVal : (⇑(ambientCorrectedLift a c).val.1) =ᵐ[ℒ] fun x ↦ a.val.1 x+c.val.1 x :=
    Lp.coeFn_add a.val.1 c.val.1
  have bVal : (⇑b.val.1) =ᵐ[ℒ] fun x ↦ -(c.val.1 x) := Lp.coeFn_neg c.val.1
  refine ⟨b,?_,?_⟩
  · filter_upwards [ae_mono Measure.restrict_le_self aVal,
      ae_mono Measure.restrict_le_self vVal,ae_mono Measure.restrict_le_self bVal,ve,
      ae_restrict_mem oΩ.measurableSet] with x ha hv hb hve hx
    have V : harmonicBorelExtension κ (⇑F) x = g x+c.val.1 x := by
      rw [gv ⟨x,hx⟩,hve,hv,ha,WΩ x hx]
    change b.val.1 x = g x - harmonicBorelExtension κ (⇑F) x
    rw [hb,V]
    ring
  · intro t
    let t' : zeroDirichletGraph (univ : Set E) :=
      ⟨t.val,zeroDirichletGraph_mono (subset_univ _) t.property⟩
    have J : inner ℝ b.val.2 t.val.2 = inner ℝ a.val.2 t.val.2 := by
      have Z := H t
      rw [inner_add_left] at Z
      change inner ℝ (-c.val.2) t.val.2 = _
      rw [inner_neg_left]
      exact (eq_neg_of_add_eq_zero_left Z).symm
    rw [J,L2.inner_def]
    have aGrad : (⇑a.val.2) =ᵐ[ℒ] gradient w := (smooth_gradient_l2 ws wc).coeFn_toLp
    have eq : (∫ x, inner ℝ (a.val.2 x) (t.val.2 x) ∂ℒ) =
        (∫ x, inner ℝ (gradient w x) (t'.val.2 x) ∂ℒ) :=
      integral_congr_ae (aGrad.mono fun x hx ↦ congrArg (fun q ↦ inner ℝ q (t.val.2 x)) hx)
    rw [eq,graph_laplace_pairing t' ws wc]
    have Lap (x : E) (hx : x ∈ Ω) : Δ w x =
        -fundamentalFluxConstant (d+1)*normalizedRadialDensity (p:E) r x := by
      have e : w =ᶠ[𝓝 x] g := by
        filter_upwards [oΩ.mem_nhds hx] with y hy
        exact WΩ y hy
      exact (laplacian_congr_nhds e).eq_of_nhds.trans (regularizedFundamentalPotential_laplacian hd _ hr x)
    have Z (x : E) : t'.val.1 x = t.val.1 x := rfl
    have j : ∀ᵐ x ∂ℒ, t'.val.1 x * Δ w x =
        -fundamentalFluxConstant (d+1)*(normalizedRadialDensity (p:E) r x*t.val.1 x) := by
      have z := (ae_restrict_iff' oΩ.measurableSet.compl).mp
        (zeroDirichletGraph_zero_outside oΩ.measurableSet t).1
      filter_upwards [z] with x h
      by_cases hx : x ∈ Ω
      · rw [Z,Lap x hx]; ring
      · rw [Z,h hx]; ring
    rw [integral_congr_ae j,integral_const_mul]
    ring

#print axioms canonicalRegularizedGreen_zeroDirichletGraph
end
end WassersteinHarmonicMapUniqueness
