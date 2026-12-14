import MathProofs.WassersteinGreenSymmetry

/-! Green representation for boundary data supported away from the
evaluation pole. A regularized Green source is used inside the
Dirichlet graph, and exact radial averaging removes the regularization
on the harmonic boundary lift. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem ambient_laplacian_eq_zero_off_tsupport {f : E → ℝ} {x : E}
    (hx : x ∉ tsupport f) : Δ f x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have e : iteratedFDeriv ℝ 2 f x = 0 := by
    by_contra h
    exact hx (support_iteratedFDeriv_subset 2 h)
  simp [e]

set_option maxHeartbeats 2100000 in
theorem canonical_boundary_integral_via_Green_away_from_support {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {f : E → ℝ} (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (away : (p:E) ∉ tsupport f) :
    (∫ y : frontier Ω, f y ∂κ p) =
      (fundamentalFluxConstant (d+1))⁻¹ *
        (∫ x in Ω, canonicalGreenCandidate oΩ κ p x * Δ f x ∂ℒ) := by
  classical
  obtain ⟨δ,d0,D⟩ := isOpen_iff.mp (oΩ.inter (isClosed_tsupport f).isOpen_compl)
    (p:E) ⟨p.property,away⟩
  let r := δ/4
  have r0 : 0 < r := by dsimp [r]; positivity
  have r2 : r < 2*r := by linarith
  have incl : closedBall (p:E) (2*r) ⊆ Ω ∩ (tsupport f)ᶜ :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans D
  have Rs : closedBall (p:E) r ⊆ closedBall (p:E) (2*r) :=
    closedBall_subset_closedBall r2.le
  have pball : closedBall (p:E) r ⊆ Ω := fun x hx ↦ (incl (Rs hx)).1
  obtain ⟨g,gval,gform⟩ := canonicalRegularizedGreen_zeroDirichletGraph oΩ hR sub κ rep hd p r0 pball
  let a := smoothAmbientGraph fs fc
  obtain ⟨c,cc,_⟩ := euclidean_harmonic_correction hR sub (Nat.succ_pos d) a.val.2
  have H : AmbientHarmonicCorrection a c := fun t ↦ by simpa only [L2.inner_def] using cc t
  obtain ⟨v,vh,ve,_⟩ := ambient_harmonic_correction_classical oΩ H
  let F : C(frontier Ω,ℝ) :=
    ⟨fun y ↦ f y,fs.continuous.comp continuous_subtype_val⟩
  have tr : SmoothDirichletTrace Ω F v := ⟨f,fs,fc,c,fun _ ↦ rfl,H,vh,ve⟩
  have repv (x : Ω) : (∫ z, F z ∂κ x) = v x := rep x F v tr
  have bΩ : Bornology.IsBounded Ω := isBounded_closedBall.subset sub
  have KF : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  letI : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp KF
  have V : EqOn (harmonicBorelExtension κ (⇑F)) v Ω := by
    intro x hx
    exact (show harmonicBorelExtension κ (⇑F) x = ∫ z, F z ∂κ ⟨x,hx⟩ from dif_pos hx).trans
      (repv ⟨x,hx⟩)
  have vs : ContDiffOn ℝ ∞ v Ω := (harmonicBorelExtension_smooth oΩ hR sub (Nat.succ_pos d)
    κ rep F.continuous.measurable (norm_nonneg F) F.norm_coe_le_norm).congr (fun x hx ↦ (V hx).symm)
  have mean := smooth_harmonic_hasInteriorRadialMean oΩ vs vh (p:E) p.property r (2*r) r0 r2
    (fun x hx ↦ (incl hx).1)
  let b : zeroDirichletGraph Ω := -c
  have bVal : (⇑b.val.1) =ᵐ[ℒ] fun x ↦ -(c.val.1 x) := Lp.coeFn_neg c.val.1
  have aVal : (⇑a.val.1) =ᵐ[ℒ] f := (smooth_test_l2 fs fc).coeFn_toLp
  have vVal : (⇑(ambientCorrectedLift a c).val.1) =ᵐ[ℒ] fun x ↦ a.val.1 x+c.val.1 x :=
    Lp.coeFn_add a.val.1 c.val.1
  have eq :
      (∫ x, normalizedRadialDensity (p:E) r x*b.val.1 x ∂ℒ) = -v p := by
    have vv : ∀ᵐ x ∂ℒ, x ∈ Ω → v x = (ambientCorrectedLift a c).val.1 x :=
      (ae_restrict_iff' oΩ.measurableSet).mp ve
    rw [mean]
    unfold normalizedRadialAverage
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [vv,bVal,aVal,vVal] with x hv hb ha hvv
    change normalizedRadialDensity (p:E) r x*b.val.1 x = -(normalizedRadialDensity (p:E) r x*v x)
    by_cases hx : x ∈ closedBall (p:E) r
    · have H := incl (Rs hx)
      have f0 : f x = 0 := image_eq_zero_of_notMem_tsupport H.2
      rw [hb,hv H.1,hvv,ha,f0,zero_add]
      ring
    · have z : normalizedRadialDensity (p:E) r x = 0 := by
        by_contra hh'
        exact hx (normalizedRadialDensity_support r0 _ hh')
      simp [z]
  let g' : zeroDirichletGraph (univ : Set E) :=
    ⟨g.val,zeroDirichletGraph_mono (subset_univ _) g.property⟩
  have J : inner ℝ g.val.2 b.val.2 = inner ℝ a.val.2 g.val.2 := by
    have Z := H g
    rw [inner_add_left] at Z
    calc
      inner ℝ g.val.2 b.val.2 = inner ℝ b.val.2 g.val.2 := real_inner_comm _ _
      _ = inner ℝ a.val.2 g.val.2 := by
        change inner ℝ (-c.val.2) g.val.2 = inner ℝ a.val.2 g.val.2
        rw [inner_neg_left]
        exact (eq_neg_of_add_eq_zero_left Z).symm
  have form := gform b
  rw [eq] at form
  rw [J,L2.inner_def] at form
  have ag : (⇑a.val.2) =ᵐ[ℒ] gradient f := (smooth_gradient_l2 fs fc).coeFn_toLp
  have ene : (∫ x, inner ℝ (a.val.2 x) (g.val.2 x) ∂ℒ) =
      (∫ x, inner ℝ (gradient f x) (g'.val.2 x) ∂ℒ) :=
    integral_congr_ae (ag.mono fun x hx ↦ congrArg (fun q ↦ inner ℝ q (g.val.2 x)) hx)
  rw [ene,graph_laplace_pairing g' fs fc] at form
  have en : (∫ x, g'.val.1 x*Δ f x ∂ℒ) =
      (∫ x in Ω, canonicalGreenCandidate oΩ κ p x*Δ f x ∂ℒ) := by
    have zz := (ae_restrict_iff' oΩ.measurableSet.compl).mp
      (zeroDirichletGraph_zero_outside oΩ.measurableSet g).1
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s:=Ω)
      (zz.mono (fun x h hx ↦ by change g.val.1 x*Δ f x = 0; simp [h hx]))]
    apply integral_congr_ae
    filter_upwards [gval] with x hx
    change g.val.1 x*Δ f x = _
    by_cases S : x ∈ tsupport f
    · have ap : r < dist x (p:E) := lt_of_not_ge (fun h ↦ (incl (Rs h)).2 S)
      rw [hx,canonicalRegularizedGreen_agrees oΩ κ p r0 ap]
    · simp [ambient_laplacian_eq_zero_off_tsupport S]
  rw [en] at form
  have C0 : (fundamentalFluxConstant (d+1)) ≠ 0 := (fundamentalFluxConstant_pos hd).ne'
  have endeq : (∫ x in Ω, canonicalGreenCandidate oΩ κ p x*Δ f x ∂ℒ) =
      fundamentalFluxConstant (d+1)*v p := by linarith only [form]
  rw [endeq,← mul_assoc,inv_mul_cancel₀ C0,one_mul]
  exact repv p

#print axioms canonical_boundary_integral_via_Green_away_from_support
end
end WassersteinHarmonicMapUniqueness
