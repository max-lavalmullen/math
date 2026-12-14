import MathProofs.SequentialOptimalBand

/-! Convert an arbitrary physical finite prior to latent scaled strengths,
preserving both its physical pushforward and actual band mass. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def strengthUnscale (T : ℕ) (x : StrengthInterval 1) :
    StrengthInterval (Real.sqrt (T:ℝ)) :=
  ⟨(x:ℝ)*Real.sqrt (T:ℝ),mul_nonneg x.2.1 (Real.sqrt_nonneg _),
    by simpa using mul_le_mul_of_nonneg_right x.2.2 (Real.sqrt_nonneg (T:ℝ))⟩

theorem measurable_strengthUnscale (T : ℕ) : Measurable (strengthUnscale T) :=
  (measurable_subtype_coe.mul_const _).subtype_mk

def finitePriorSubtype (μ : Measure ℝ) (hμ : FinitePrior μ) :
    ProbabilityMeasure (StrengthInterval 1) := by
  let m := μ.comap (fun x : StrengthInterval 1 ↦ (x:ℝ))
  have hmap : m.map (fun x : StrengthInterval 1 ↦ (x:ℝ)) = μ := by
    rw [show m.map (fun x : StrengthInterval 1 ↦ (x:ℝ)) = μ.restrict (Icc 0 1) from
      map_comap_subtype_coe isClosed_Icc.measurableSet _,Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ)]
  refine ⟨m,⟨?_⟩⟩
  letI := hμ.1
  have h := congrArg (fun m : Measure ℝ ↦ m univ) hmap
  change (m.map (fun x : StrengthInterval 1 ↦ (x:ℝ))) univ = μ univ at h
  calc
    m univ = (m.map (fun x : StrengthInterval 1 ↦ (x:ℝ))) univ := by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
    _ = μ univ := h
    _ = 1 := measure_univ

theorem finitePriorSubtype_map (μ : Measure ℝ) (hμ : FinitePrior μ) :
    (finitePriorSubtype μ hμ : Measure (StrengthInterval 1)).map
      (fun x : StrengthInterval 1 ↦ (x:ℝ)) = μ := by
  unfold finitePriorSubtype
  change (μ.comap (fun x : StrengthInterval 1 ↦ (x:ℝ))).map (fun x : StrengthInterval 1 ↦ (x:ℝ)) = μ
  rw [map_comap_subtype_coe isClosed_Icc.measurableSet _,Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ)]

def latentFinitePrior (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ) :
    ProbabilityMeasure (StrengthInterval (Real.sqrt (T:ℝ))) :=
  (finitePriorSubtype μ hμ).map (measurable_strengthUnscale T).aemeasurable

theorem scaledFinitePrior_latent (T : ℕ) (hT : 0 < T) (μ : Measure ℝ) (hμ : FinitePrior μ) :
    scaledFinitePrior T (latentFinitePrior T μ hμ) = μ := by
  rw [scaledFinitePrior,latentFinitePrior,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (show Measurable (fun x : StrengthInterval (Real.sqrt (T:ℝ)) ↦ localAccuracy T x)
      from measurable_subtype_coe.div_const _) (measurable_strengthUnscale T)]
  rw [show (fun x : StrengthInterval (Real.sqrt (T:ℝ)) ↦ localAccuracy T x) ∘ strengthUnscale T =
      (fun x : StrengthInterval 1 ↦ (x:ℝ)) from funext fun x ↦
    mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (by exact_mod_cast hT)).ne']
  exact finitePriorSubtype_map μ hμ

theorem latentFinitePrior_band (T : ℕ) (μ : Measure ℝ) (hμ : FinitePrior μ) (ℓ L : ℝ) :
    (latentFinitePrior T μ hμ : Measure (StrengthInterval (Real.sqrt (T:ℝ)))).real (scaledStrengthBand _ ℓ L) =
      μ.real (finiteScaledBandSet T ℓ L) := by
  have hS : MeasurableSet (scaledStrengthBand (Real.sqrt (T:ℝ)) ℓ L) :=
    isClosed_Icc.measurableSet.preimage measurable_subtype_coe
  have hU : MeasurableSet (finiteScaledBandSet T ℓ L) :=
    isClosed_Icc.measurableSet.preimage (measurable_id.mul_const _)
  rw [measureReal_def,measureReal_def,latentFinitePrior,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_strengthUnscale T) hS]
  have hh := congrArg (fun m : Measure ℝ ↦ m (finiteScaledBandSet T ℓ L)) (finitePriorSubtype_map μ hμ)
  change ((finitePriorSubtype μ hμ : Measure (StrengthInterval 1)).map
      (fun x : StrengthInterval 1 ↦ (x:ℝ))) (finiteScaledBandSet T ℓ L) = μ _ at hh
  rw [Measure.map_apply measurable_subtype_coe hU] at hh
  exact congrArg ENNReal.toReal hh

#print axioms scaledFinitePrior_latent
#print axioms latentFinitePrior_band
end
end MathProofs.SequentialRobustLearning
