import MathProofs.WassersteinActualClosedSegment
import MathProofs.WassersteinCountablePlaqueDispatch

/-! Preserve the original chart law, original projected velocity, and
continuous endpoint representative in the regularized line construction. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2600000
variable {d q : ℕ} {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [SFinite μ]
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "ν" => (μ.prod (volume : Measure ℝ))

theorem actual_line_interior_pair_dispatch {Ω : Set E}
    (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (hv : AdmissibleVelocity ((T) ⁻¹' Ω) κ v) (mv : ∀ i, Measurable (v i))
    {K : Set Y} (hK : IsCompact K) (neK : K.Nonempty)
    (sκ : ∀ᵐ x ∂(volume.restrict ((T) ⁻¹' Ω)), κ x Kᶜ = 0)
    {A : Z×ℝ → E} (hA : MeasurePreserving A ν ℒ) {e : E}
    (line : ∀ x t, A (x,t) = A (x,0)+t • e)
    (cA : Continuous A) {h : ℝ} (h0 : 0 ≤ h) :
    let H (x : Z) (u : ℝ) := (T).symm (A (x,u))
    let Q (x : Z) (u : ℝ) := ∫ y,
      ‖dualEuclidean q (phaseDirectionalVelocity e v (H x u,y))‖^2 ∂κ (H x u)
    let F (x : Z) (u : ℝ) := κ (H x u)
    (MeasurableSet {z : Z×ℝ | (∀ t ∈ Icc z.2 (z.2+h), A (z.1,t) ∈ Ω) →
      wassersteinSquared (F z.1 z.2) (F z.1 (z.2+h)) ≤
        ENNReal.ofReal (h*(∫ u in Ioc z.2 (z.2+h), Q z.1 u))}) →
    ∀ᵐ z ∂ν, (∀ t ∈ Icc z.2 (z.2+h), A (z.1,t) ∈ Ω) →
      wassersteinSquared (F z.1 z.2) (F z.1 (z.2+h)) ≤
        ENNReal.ofReal (h*(∫ u in Ioc z.2 (z.2+h), Q z.1 u)) := by
  intro H Q F mP
  apply a_e_rational_plaque_dispatch cA oΩ h0 F
    (fun x t α β ↦ wassersteinSquared α β ≤ ENNReal.ofReal (h*(∫ u in Ioc t (t+h), Q x u))) mP
  intro p Qr pq B
  have mB : MeasurableSet B := (isOpen_continuous_closed_line_slab cA oΩ _ _).measurableSet
  let s : ℝ := (Qr:ℝ)-(p:ℝ)
  have s0 : 0 < s := sub_pos.mpr pq
  have inside (x : Z) (hx : x ∈ B) (u : ℝ) (hu : u ∈ Ioc 0 s) :
      A (x,u+(p:ℝ)) ∈ Ω := by
    exact hx _ ⟨by linarith [hu.1],by have htop := hu.2; dsimp [s] at htop; linarith⟩
  have G := actual_line_closed_segment_upper oΩ bΩ ch hv mv hK neK sκ hA line
    (g:=fun _ : Z ↦ (p:ℝ)) measurable_const mB s0 inside
  filter_upwards [G] with x hx
  obtain ⟨β,l,il,cβ,ls,ag,upper⟩ := hx
  refine ⟨fun u ↦ confinedLaw (β u),?_ ,?_⟩
  · filter_upwards [ag] with u hu
    exact hu.trans (ls u)
  · intro t ht ht'
    let a := t-(p:ℝ)
    let b := t+h-(p:ℝ)
    have a0 : 0 ≤ a := sub_nonneg.mpr ht.le
    have ab : a ≤ b := sub_le_sub_right (le_add_of_nonneg_right h0) _
    have bs : b ≤ s := sub_le_sub_right ht'.le _
    have est := upper.2 a b a0 ab bs
    have eqA : (∫ u in Ioc a b, (Ioc 0 s).indicator
        (fun w ↦ ∫ y, ‖dualEuclidean q
          (phaseDirectionalVelocity e v (phaseLineSource A (fun _ : Z ↦ (p:ℝ)) x w,y))‖^2 ∂l w) u) =
        ∫ u in Ioc a b, Q x (u+(p:ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hu0 : u ∈ Ioc 0 s := ⟨a0.trans_lt hu.1,hu.2.trans bs⟩
      rw [indicator_of_mem hu0,ls]
      rfl
    have eqLen : b-a=h := by dsimp [a,b]; ring
    have sh := plaque_shifted_action_interval (Q x) t (t+h) (p:ℝ)
    change wassersteinSquared (confinedLaw (β a)) (confinedLaw (β b)) ≤
      ENNReal.ofReal ((b-a)*(∫ u in Ioc a b, (Ioc 0 s).indicator
        (fun w ↦ ∫ y, ‖dualEuclidean q
          (phaseDirectionalVelocity e v (phaseLineSource A (fun _ : Z ↦ (p:ℝ)) x w,y))‖^2 ∂l w) u)) at est
    rw [eqA,eqLen,show (∫ u in Ioc a b, Q x (u+(p:ℝ))) = _ from sh] at est
    exact est

#print axioms actual_line_interior_pair_dispatch
end
end WassersteinHarmonicMapUniqueness
