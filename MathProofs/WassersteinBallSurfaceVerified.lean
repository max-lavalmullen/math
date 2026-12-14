import MathProofs.WassersteinSphereSurfaceMass
import MathProofs.WassersteinBallSurfaceNullSets

open MeasureTheory Set
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 500000
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem ball_surface_mass_positive_finite (c : E) {R : ℝ} (R0 : 0 < R) (hd : 0 < d) :
    0 < (μH[(d-1:ℕ)] : Measure E) (frontier (Metric.ball c R)) ∧
      (μH[(d-1:ℕ)] : Measure E) (frontier (Metric.ball c R)) < ⊤ := by
  let e : E := EuclideanSpace.single ⟨0,hd⟩ (1:ℝ)
  have e1 : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_single]
  letI : Fact (Module.finrank ℝ E = (d-1)+1) := ⟨by
    have hdd : d = (d-1)+1 := by omega
    simpa only [finrank_euclideanSpace_fin] using hdd⟩
  rw [frontier_ball c R0.ne']
  exact sphere_surface_mass_positive_finite (n := d-1) e e1 c R0

theorem ball_harmonic_surface_equivalence (c : E) {R : ℝ} (R0 : 0 < R) (hd : 0 < d)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x)
    (x : Metric.ball c R) :
    let ν := Measure.map (Subtype.val : frontier (Metric.ball c R) → E) (μ x : Measure _)
    let σ := (μH[(d-1:ℕ)] : Measure E).restrict (frontier (Metric.ball c R))
    ν ≪ σ ∧ σ ≪ ν := by
  have h := ball_surface_mass_positive_finite c R0 hd
  exact ball_ambient_harmonic_same_surface_null_sets c R0 hd μ μc rep (by positivity : 0 ≤ ((d-1:ℕ):ℝ))
    h.1.ne' h.2.ne x

theorem ball_center_harmonic_eq_normalized_surface_measure (c : E) {R : ℝ} (R0 : 0 < R)
    (hd : 0 < d)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x) :
    let B := frontier (Metric.ball c R)
    let σ := (μH[(d-1:ℕ)] : Measure E).restrict B
    Measure.map (Subtype.val : B → E) (μ ⟨c,Metric.mem_ball_self R0⟩ : Measure B) =
      (σ univ)⁻¹ • σ := by
  let B := frontier (Metric.ball c R)
  let H : Measure B := μH[(d-1:ℕ)]
  let j : B → E := Subtype.val
  let σ := (μH[(d-1:ℕ)] : Measure E).restrict B
  have ji : Isometry j := Isometry.of_dist_eq (fun _ _ ↦ rfl)
  have jH : Measure.map j H = σ := by
    simpa only [j,Subtype.range_val,σ] using ji.map_hausdorffMeasure (Or.inl (by positivity : 0 ≤ ((d-1:ℕ):ℝ)))
  have mass : H univ = σ univ := calc
    _ = Measure.map j H univ := by
      rw [Measure.map_apply ji.continuous.measurable MeasurableSet.univ,preimage_univ]
    _ = _ := by rw [jH]
  have fin := ball_surface_mass_positive_finite c R0 hd
  have mass' : H univ = (μH[(d-1:ℕ)] : Measure E) B := mass.trans (Measure.restrict_apply_univ B)
  have hn : H univ ≠ 0 := mass'.trans_ne fin.1.ne'
  have ht : H univ ≠ ⊤ := mass'.trans_ne fin.2.ne
  have eq := centered_harmonic_measure_is_normalized_hausdorff c R0 hd μ μc rep
    (by positivity : 0 ≤ ((d-1:ℕ):ℝ)) hn ht
  change Measure.map j (μ ⟨c,Metric.mem_ball_self R0⟩ : Measure B) = (σ univ)⁻¹ • σ
  rw [eq,Measure.map_smul, ← show H = μH[(d-1:ℕ)] from rfl,jH,mass]

/-- Existence of genuine harmonic measures, determined by the exact smooth
Dirichlet lift, with the surface-measure conclusions and no geometric premises. -/
theorem ball_harmonic_measure_exists_with_surface_law (c : E) {R : ℝ} (R0 : 0 < R) (hd : 0 < d) :
    let Ω := Metric.ball c R
    let B := frontier Ω
    let σ := (μH[(d-1:ℕ)] : Measure E).restrict B
    ∃ μ : Ω → ProbabilityMeasure B, Continuous μ ∧
      (∀ (x : Ω) (f : C(B,ℝ)) (v : E → ℝ), SmoothDirichletTrace Ω f v →
        (∫ z, f z ∂(μ x : Measure B)) = v x) ∧
      (∀ x : Ω, Measure.map (Subtype.val : B → E) (μ x : Measure B) ≪ σ ∧
        σ ≪ Measure.map (Subtype.val : B → E) (μ x : Measure B)) ∧
      (Measure.map (Subtype.val : B → E) (μ ⟨c,Metric.mem_ball_self R0⟩ : Measure B) =
        (σ univ)⁻¹ • σ) := by
  let Ω := Metric.ball c R
  have bs : Ω ⊆ Metric.closedBall 0 (‖c‖ + R) := by
    intro z hz
    have hz' : dist z c < R := hz
    change dist z 0 ≤ _
    apply (dist_triangle z c (0:E)).trans
    rw [dist_zero_right]
    linarith
  obtain ⟨μ,κ,μc,_,eq,rep⟩ := source_boundary_harmonic_kernel Metric.isOpen_ball
    (by positivity : 0 ≤ ‖c‖+R) bs hd
  have P (x : Ω) (f : C(frontier Ω,ℝ)) (v : E → ℝ) (h : SmoothDirichletTrace Ω f v) :
      (∫ z, f z ∂(μ x : Measure (frontier Ω))) = v x := by
    rw [← eq x]
    exact rep x f v h
  exact ⟨μ,μc,P,ball_harmonic_surface_equivalence c R0 hd μ μc P,
    ball_center_harmonic_eq_normalized_surface_measure c R0 hd μ μc P⟩

#print axioms ball_surface_mass_positive_finite
#print axioms ball_harmonic_surface_equivalence
#print axioms ball_center_harmonic_eq_normalized_surface_measure
#print axioms ball_harmonic_measure_exists_with_surface_law
end
end WassersteinHarmonicMapUniqueness
