import MathProofs.WassersteinAntipodalScalarMinimum

/-! Exact singular counterexample lifts for any scalar pair with the
specified harmonic minimality, positivity, and disjoint-axis trace. -/
open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal BigOperators Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1500000

theorem signedAtom_smooth {d : ℕ} {u v : Coord d → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 (fun x ↦ signedAtom (u x) (v x)) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact hu
  · exact hv

theorem signedAtom_reflection_action_density {d : ℕ} {u v : Coord d → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : Coord d) :
    atomPathDensity (fun y ↦ signedAtom (u y) (-v y)) x =
      atomPathDensity (fun y ↦ signedAtom (u y) (v y)) x := by
  unfold atomPathDensity
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have pp (j : Fin 2) : DifferentiableAt ℝ (fun y ↦ signedAtom (u y) (v y) j) x :=
    ((contDiff_pi.mp (signedAtom_smooth hu hv)) j).differentiable le_rfl x
  have pm (j : Fin 2) : DifferentiableAt ℝ (fun y ↦ signedAtom (u y) (-v y) j) x :=
    ((contDiff_pi.mp (signedAtom_smooth hu hv.neg)) j).differentiable le_rfl x
  rw [fderiv_pi pm,fderiv_pi pp]
  fin_cases j
  · rfl
  · change ((fderiv ℝ (fun y ↦ -v y) x) (Pi.single i 1))^2 =
      ((fderiv ℝ v x) (Pi.single i 1))^2
    rw [show (fun y ↦ -v y) = -v from rfl,fderiv_neg,neg_apply,neg_sq]

def unitTargetSquare : Set (Coord 2) := Icc (-1) 1

theorem signedAtom_in_unitSquare {u v : ℝ} (hu : |u|≤1) (hv : |v|≤1) :
    signedAtom u v ∈ unitTargetSquare ∧ -signedAtom u v ∈ unitTargetSquare := by
  have H (j : Fin 2) : |signedAtom u v j| ≤ 1 := by
    fin_cases j
    · exact hu
    · exact hv
  have H1 (j : Fin 2) := abs_le.mp (H j)
  have H2 (j : Fin 2) : |(-signedAtom u v) j| ≤ 1 := by simpa only [Pi.neg_apply,abs_neg] using H j
  exact ⟨⟨fun j ↦ (H1 j).1,fun j ↦ (H1 j).2⟩,
    ⟨fun j ↦ (abs_le.mp (H2 j)).1,fun j ↦ (abs_le.mp (H2 j)).2⟩⟩

theorem signed_antipodal_common_minimum {d : ℕ} {I : Type*} {Ω : Set (Coord d)}
    (hΩ : IsOpen Ω) (fin : volume Ω < ⊤) {F : Filter I} {path : Coord d → I → Coord d}
    (p : ∀ᵐ ξ ∂boundarySurface Ω, Tendsto (path ξ) F (𝓝 ξ))
    {u v : Coord d → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (bu : ∀ x, |u x| ≤ 1) (bv : ∀ x, |v x| ≤ 1)
    (pu : ∀ x∈Ω, 0 < u x) (pv : ∀ x∈Ω, 0 < v x)
    (axes : ∀ᵐ ξ ∂boundarySurface Ω, u ξ = 0 ∨ v ξ = 0)
    (fa : (∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity (fun y ↦ signedAtom (u y) (v y)) x)) < ⊤)
    (h : ScalarSegmentEnergyLower Ω F path (fun x ↦ signedAtom |u x| |v x|)
      ((1/2:ℝ≥0∞)*∫⁻ x in Ω, ENNReal.ofReal (atomPathDensity (fun y ↦ signedAtom (u y) (v y)) x))) :
    let a (x : Coord d) := signedAtom (u x) (v x)
    let b (x : Coord d) := signedAtom (u x) (-v x)
    let k := antipodalKernel a (signedAtom_smooth hu hv).continuous.measurable
    let l := antipodalKernel b (signedAtom_smooth hu hv.neg).continuous.measurable
    SegmentClass Ω unitTargetSquare F path k k ∧ SegmentClass Ω unitTargetSquare F path k l ∧
      dirichletEnergy Ω k = dirichletEnergy Ω l ∧
      (∀ x∈Ω, k x ≠ l x) ∧
      ∀ (κ : Kernel (Coord d) (Coord 2)) [IsMarkovKernel κ],
        SegmentClass Ω unitTargetSquare F path k κ →
        (∀ x, κ x unitTargetSquareᶜ = 0) → dirichletEnergy Ω k ≤ dirichletEnergy Ω κ := by
  intro a b k l
  let ak : ContDiff ℝ 1 a := signedAtom_smooth hu hv
  let al : ContDiff ℝ 1 b := signedAtom_smooth hu hv.neg
  have cp : IsCompact unitTargetSquare := isCompact_Icc
  have sc (x : Coord d) : SupportedLaw unitTargetSquare (k x) := by
    rw [antipodalKernel_apply]
    have A := signedAtom_in_unitSquare (bu x) (bv x)
    exact antipodalLaw_supported cp.isClosed.measurableSet A.1 A.2
  have sd (x : Coord d) : SupportedLaw unitTargetSquare (l x) := by
    rw [antipodalKernel_apply]
    have A := signedAtom_in_unitSquare (v:= - v x) (bu x) (by simpa only [abs_neg] using bv x)
    exact antipodalLaw_supported cp.isClosed.measurableSet A.1 A.2
  have T₁ : SegmentClass Ω unitTargetSquare F path k k := ⟨Eventually.of_forall sc,
    antipodal_kernel_segmentTrace ak.continuous ak.continuous.measurable p (Eventually.of_forall fun _ ↦ rfl)⟩
  have T₂ : SegmentClass Ω unitTargetSquare F path k l := ⟨Eventually.of_forall sd,
    antipodal_kernel_segmentTrace al.continuous ak.continuous.measurable p
      (axes.mono fun x hx ↦ (antipodalSigns_same_on_axes _ _ hx).symm)⟩
  have R : (fun x j ↦ coordinateRMS (k x) j) = fun x ↦ signedAtom |u x| |v x| := by
    funext x j
    rw [antipodalKernel_apply,coordinateRMS_antipodalLaw]
    fin_cases j <;> rfl
  have Sa (x : Coord d) (hx : x∈Ω) : a x ≠ -a x := by
    intro e
    have D := congrFun e (0:Fin 2)
    change u x = -u x at D
    linarith [pu x hx]
  have Sb (x : Coord d) (hx : x∈Ω) : b x ≠ -b x := by
    intro e
    have D := congrFun e (0:Fin 2)
    change u x = -u x at D
    linarith [pu x hx]
  have pathEq : atomPathDensity b = atomPathDensity a :=
    funext fun x ↦ signedAtom_reflection_action_density hu hv x
  have fb : (∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity b x)) < ⊤ := by rw [pathEq]; exact fa
  have H₁ : ScalarSegmentEnergyLower Ω F path (fun x j ↦ coordinateRMS (k x) j)
      ((1/2:ℝ≥0∞)*∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity a x)) := by rw [R]; exact h
  have H₂ : ScalarSegmentEnergyLower Ω F path (fun x j ↦ coordinateRMS (k x) j)
      ((1/2:ℝ≥0∞)*∫⁻ x in Ω,ENNReal.ofReal (atomPathDensity b x)) := by rw [pathEq]; exact H₁
  obtain ⟨ea,ma⟩ := antipodal_minimal_of_scalar_trace_lower hΩ fin cp (fun x ↦ (sc x).2)
    ak Sa (fun x ↦ (sc x).2) T₁ fa H₁
  obtain ⟨eb,_⟩ := antipodal_minimal_of_scalar_trace_lower hΩ fin cp (fun x ↦ (sc x).2)
    al Sb (fun x ↦ (sd x).2) T₂ fb H₂
  rw [pathEq] at eb
  refine ⟨T₁,T₂,ea.trans eb.symm,?_,ma⟩
  intro x hx
  rw [antipodalKernel_apply,antipodalKernel_apply]
  exact antipodalSigns_distinct_interior (pu x hx) (pv x hx)

#print axioms signed_antipodal_common_minimum
end
end WassersteinHarmonicMapUniqueness
