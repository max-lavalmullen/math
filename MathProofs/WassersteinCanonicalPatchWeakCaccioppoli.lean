import MathProofs.WassersteinWeakDirichletCaccioppoli
import MathProofs.WassersteinCanonicalGreenZeroDirichlet
import MathProofs.WassersteinZeroDirichletSupport

/-! The exact canonical Green patch Caccioppoli inequality, with
cutoffs meeting the boundary, from its pole-free Dirichlet graph. -/
open Set Filter Metric MeasureTheory ProbabilityTheory MeasureTheory.Measure InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem patch_cutoff_integral_transfer {Ω D K P : Set E} (mΩ : MeasurableSet Ω)
    (mD : MeasurableSet D) (mP : MeasurableSet P) {f g w : E → ℝ}
    (shape : ∀ x ∈ K, x ∈ Ω ↔ x ∈ D)
    (sub : Ω ∩ K ⊆ P)
    (zG : ∀ᵐ x ∂((ℒ).restrict Ωᶜ), g x = 0)
    (eg : g =ᵐ[(ℒ).restrict P] f) (zw : ∀ x ∉ K, w x = 0) :
    (∫ x : E, w x*g x ∂ℒ) = ∫ x in D, w x*f x ∂ℒ := by
  rw [← integral_indicator mD]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' mΩ.compl).mp zG,
    (ae_restrict_iff' mP).mp eg] with x hz he
  by_cases hK : x ∈ K
  · by_cases hΩ : x ∈ Ω
    · rw [indicator_of_mem ((shape x hK).mp hΩ),he (sub ⟨hΩ,hK⟩)]
    · rw [indicator_of_notMem (fun h => hΩ ((shape x hK).mpr h)),hz hΩ,mul_zero]
  · rw [zw x hK,zero_mul]
    by_cases hD : x ∈ D
    · rw [indicator_of_mem hD,zw x hK,zero_mul]
    · rw [indicator_of_notMem hD]

set_option maxHeartbeats 2300000 in
theorem canonical_green_patch_caccioppoli {Ω D : Set E}
    (oΩ : IsOpen Ω) (mD : MeasurableSet D) (bΩ : Bornology.IsBounded Ω)
    {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    {ψ : E → ℝ} (ps : ContDiff ℝ ∞ ψ) (pc : HasCompactSupport ψ)
    (shape : ∀ x ∈ tsupport ψ, x ∈ Ω ↔ x ∈ D)
    (safe : Disjoint (tsupport ψ) (closedBall (p:E) s)) :
    (∫ x in D, (ψ x)^2*‖gradient (canonicalGreenCandidate oΩ κ p) x‖^2 ∂ℒ) ≤
      4*(∫ x in D, (canonicalGreenCandidate oΩ κ p x)^2*‖gradient ψ x‖^2 ∂ℒ) := by
  let Q := closedBall (p:E) s
  let K := tsupport ψ
  let u := canonicalGreenCandidate oΩ κ p
  have hQ : MeasurableSet Q := isClosed_closedBall.measurableSet
  have hP : MeasurableSet (Ω \ Q) := oΩ.measurableSet.diff hQ
  have c : Ω ∩ K ⊆ Ω \ Q := fun x hx => ⟨hx.1,fun h => disjoint_left.mp safe hx.2 h⟩
  obtain ⟨v,vs,vg,vw⟩ := canonicalGreenCandidate_boundary_zeroDirichlet_gradient
    oΩ bΩ R0 sub κ rep hd p s0 inside
  obtain ⟨zs,zg⟩ := zeroDirichletGraph_zero_outside oΩ.measurableSet v
  have w := weak_dirichlet_boundary_caccioppoli v hQ vw ps pc safe
  have z1 : ∀ᵐ x ∂((ℒ).restrict Ωᶜ), ‖v.val.2 x‖^2 = 0 :=
    zg.mono fun x hx => by simp [hx]
  have z2 : ∀ᵐ x ∂((ℒ).restrict Ωᶜ), (v.val.1 x)^2 = 0 :=
    zs.mono fun x hx => by simp [hx]
  have vg' : (fun x => ‖v.val.2 x‖^2) =ᵐ[(ℒ).restrict (Ω \ Q)] (fun x => ‖gradient u x‖^2) :=
    vg.symm.mono fun x hx => congrArg (fun y : E => ‖y‖^2) hx
  have vs' : (fun x => (v.val.1 x)^2) =ᵐ[(ℒ).restrict (Ω \ Q)] (fun x => (u x)^2) :=
    vs.symm.mono fun x hx => congrArg (fun y : ℝ => y^2) hx
  have e1 := patch_cutoff_integral_transfer oΩ.measurableSet mD hP shape c z1 vg'
    (fun x hx => show (ψ x)^2 = 0 by simp [image_eq_zero_of_notMem_tsupport hx])
  have e2 := patch_cutoff_integral_transfer oΩ.measurableSet mD hP shape c z2 vs'
    (fun x hx => show ‖gradient ψ x‖^2 = 0 by
      simp [gradient,fderiv_of_notMem_tsupport ℝ hx])
  rw [e1] at w
  simp_rw [mul_comm (v.val.1 _ ^ 2) (‖gradient ψ _‖^2)] at w
  rw [e2] at w
  simpa only [mul_comm (‖gradient ψ _‖^2) (u _ ^ 2)] using w

#print axioms canonical_green_patch_caccioppoli
end
end WassersteinHarmonicMapUniqueness
