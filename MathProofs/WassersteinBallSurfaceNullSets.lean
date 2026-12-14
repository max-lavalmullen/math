import MathProofs.WassersteinBallSurfaceIdentification

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

/-- The ambient harmonic measure of any ball pole has exactly the ambient
surface null sets, conditional only on the finite positive surface mass. -/
theorem ball_ambient_harmonic_same_surface_null_sets (c : E) {R : ℝ} (R0 : 0 < R)
    (hd : 0 < d)
    (μ : Metric.ball c R → ProbabilityMeasure (frontier (Metric.ball c R)))
    (μc : Continuous μ)
    (rep : ∀ (x : Metric.ball c R) (f : C(frontier (Metric.ball c R),ℝ)) (v : E → ℝ),
      SmoothDirichletTrace (Metric.ball c R) f v →
        (∫ z, f z ∂(μ x : Measure (frontier (Metric.ball c R)))) = v x)
    {s : ℝ} (s0 : 0 ≤ s)
    (hn : (μH[s] : Measure E) (frontier (Metric.ball c R)) ≠ 0)
    (ht : (μH[s] : Measure E) (frontier (Metric.ball c R)) ≠ ⊤)
    (x : Metric.ball c R) :
    let ν := Measure.map (Subtype.val : frontier (Metric.ball c R) → E) (μ x : Measure _)
    let σ := (μH[s] : Measure E).restrict (frontier (Metric.ball c R))
    ν ≪ σ ∧ σ ≪ ν := by
  let Ω := Metric.ball c R
  let B := frontier Ω
  let y : Ω := ⟨c,Metric.mem_ball_self R0⟩
  let H : Measure B := μH[s]
  let j : B → E := Subtype.val
  have ji : Isometry j := Isometry.of_dist_eq (fun _ _ ↦ rfl)
  have jm := MeasurableEmbedding.subtype_coe (isClosed_frontier (s := Ω)).measurableSet
  have jH : Measure.map j H = (μH[s] : Measure E).restrict B := by
    simpa only [j,Subtype.range_val] using ji.map_hausdorffMeasure (Or.inl s0)
  have mass : H univ = (μH[s] : Measure E) B := calc
    _ = Measure.map j H univ := by
      rw [Measure.map_apply ji.continuous.measurable MeasurableSet.univ,preimage_univ]
    _ = _ := by rw [jH,Measure.restrict_apply_univ]
  have yH := centered_harmonic_measure_is_normalized_hausdorff c R0 hd μ μc rep s0
    (mass ▸ hn) (mass ▸ ht)
  let κ := continuousProbabilityKernel μc
  haveI : IsMarkovKernel κ := continuousProbabilityKernel_isMarkov μc
  have bs : Ω ⊆ Metric.closedBall 0 (‖c‖ + R) := by
    intro z hz
    have hz' : dist z c < R := hz
    change dist z 0 ≤ _
    apply (dist_triangle z c (0:E)).trans
    rw [dist_zero_right]
    linarith
  have poles (a b : Ω) : (μ a : Measure B) ≪ (μ b : Measure B) :=
    source_boundary_harmonic_same_null_sets Metric.isOpen_ball ((convex_ball c R).isPreconnected)
      (by positivity : 0 ≤ ‖c‖+R) bs hd κ rep b a
  have mxy := poles x y
  have myx := poles y x
  change (μ y : Measure B) = (H univ)⁻¹ • H at yH
  rw [yH] at mxy myx
  have A := mxy.trans (Measure.smul_absolutelyContinuous (μ := H))
  have C := (Measure.absolutelyContinuous_smul (μ := H)
    (ENNReal.inv_ne_zero.mpr (mass ▸ ht))).trans myx
  change Measure.map j (μ x : Measure B) ≪ (μH[s] : Measure E).restrict B ∧
      (μH[s] : Measure E).restrict B ≪ Measure.map j (μ x : Measure B)
  rw [← jH]
  exact ⟨jm.absolutelyContinuous_map A,jm.absolutelyContinuous_map C⟩

#print axioms ball_ambient_harmonic_same_surface_null_sets
end
end WassersteinHarmonicMapUniqueness
