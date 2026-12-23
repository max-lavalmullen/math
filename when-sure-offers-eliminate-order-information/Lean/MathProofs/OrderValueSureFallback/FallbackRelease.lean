import MathProofs.OrderValueSureFallback.FallbackCompression
namespace Fallback
open OrderValue ManySure MeasureTheory Finset Filter Topology Set
noncomputable section

theorem arbitrary_law_family {k : ℕ} (Ω : Fin k→Type*) [∀ i,MeasurableSpace (Ω i)]
    (P : ∀ i,Measure (Ω i)) [∀ i,IsProbabilityMeasure (P i)]
    (X : ∀ i,Ω i→ℝ)
    (hX : ∀ i,Measurable (X i)) (iX : ∀ i,Integrable (X i) (P i))
    (nX : ∀ i,∀ᵐ t ∂P i,0≤X i t)
    (mX : ∀ i,integralStage (P i) (X i) 0=1) :
    (fun i=>integralStage (P i) (X i))∈lawFamily k := by
  intro i
  have E : integralStage (Measure.map (X i) (P i)) id=integralStage (P i) (X i) := by
    funext t
    unfold integralStage
    exact integral_map (hX i).aemeasurable ((measurable_id.max measurable_const).aestronglyMeasurable)
  refine ⟨Measure.map (X i) (P i),isProbabilityMeasure_map (hX i).aemeasurable,
    id,measurable_id,?_,?_,?_,E.symm⟩
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable (hX i).aemeasurable).2 (iX i)
  · exact (ae_map_iff (hX i).aemeasurable (by exact measurableSet_le measurable_const measurable_id)).2 (nX i)
  · rw [E,mX i]

theorem limit_one_iff (k : ℕ) : Tendsto (worstSure k) atTop (𝓝 1) ↔ k≤2 := by
  constructor
  · intro H
    exact (vanishing_iff k).1 (tendsto_nhds_unique (worst_limit k) H)
  · intro H
    simpa [worst_small k H] using worst_limit k

theorem large_finite_upper (k m : ℕ) (hk:3≤k) :
    worstSure k m≤246516634/249773107+(k:ℝ)/((k+m:ℕ):ℝ) := by
  have H:=abs_le.mp (worst_uniform k m (by omega))
  linarith only [H.2,worst_large k hk]

theorem worstBase_three_four_points : worstBase 3=sInf fourBaseSet := by
  unfold worstBase baseInf
  rw [fourBaseSet_exact]

#print axioms arbitrary_law_family
#print axioms hidden_uniform_bound
#print axioms revealed_uniform_bound
#print axioms witness_base_values
#print axioms fourBaseSet_exact
#print axioms integrable_uniform_fallback
#print axioms worst_uniform
#print axioms worst_limit
#print axioms limit_one_iff
#print axioms worst_large
#print axioms large_finite_upper
#print axioms witness_bound
#print axioms worstBase_three_four_points
#print axioms fallback_four_support
end
end Fallback
