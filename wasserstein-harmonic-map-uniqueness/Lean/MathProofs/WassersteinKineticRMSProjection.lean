import MathProofs.WassersteinPhaseMixture
import MathProofs.WassersteinGaussianFisherCompact
import MathProofs.WassersteinSquareMoment
import MathProofs.WassersteinWeakSqrtMoment
import MathProofs.WassersteinRMSEnergy

/-! For the actual compact-target continuity equation the derivative
of the coordinate RMS spends at most that coordinate's kinetic energy. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1500000

theorem kinetic_coordinateRMS_weak_and_energy {d q : ℕ} {Ω : Set (Coord d)}
    (hΩ : IsOpen Ω) (fin : volume Ω < ⊤)
    {κ : Kernel (Coord d) (Coord q)} [IsMarkovKernel κ]
    {v : Fin d → Phase d q → Coord q} (hv : AdmissibleVelocity Ω κ v)
    (mv : ∀ i, Measurable (v i))
    {S : Set (Coord q)} (hS : IsCompact S) (cs : ∀ x, κ x Sᶜ = 0)
    (i : Fin d) (j : Fin q) :
    let U (x : Coord d) := coordinateRMS (κ x) j
    let L (x : Coord d) := ∫ y,y j*v i (x,y) j ∂κ x
    let W (x : Coord d) := ∫ y,(v i (x,y) j)^2 ∂κ x
    weakDirectionalDerivative volume Ω (Pi.single i 1) U (fun x ↦ L x/U x) ∧
      Integrable (fun x ↦ (L x/U x)^2) (volume.restrict Ω) ∧
      (∫ x in Ω,(L x/U x)^2) ≤ ∫ x in Ω,W x := by
  intro U L W
  haveI := phaseFinite Ω κ fin
  haveI : IsFiniteMeasure ((volume : Measure (Coord d)).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact fin⟩
  let m (x : Coord d) := ∫ y,(y j)^2 ∂κ x
  let A := Ω.indicator L
  let B := Ω.indicator W
  have obs := scalar_square_moment_weak hΩ.measurableSet hv hS (Eventually.of_forall cs) i j
  have mJ : Measurable (fun y : Coord q ↦ y j) := measurable_pi_apply j
  have mV : Measurable (fun p : Phase d q ↦ v i p j) := (measurable_pi_apply j).comp (mv i)
  have mm : Measurable m :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun (_:Coord d) y ↦ (y j)^2)
      ((mJ.comp measurable_snd).pow_const 2).stronglyMeasurable).measurable
  have mL : Measurable L :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun x y ↦ y j*v i (x,y) j)
      ((mJ.comp measurable_snd).mul mV).stronglyMeasurable).measurable
  have mW : Measurable W :=
    (StronglyMeasurable.integral_kernel_prod_right (κ:=κ) (f:=fun x y ↦ (v i (x,y) j)^2)
      (mV.pow_const 2).stronglyMeasurable).measurable
  obtain ⟨R0,br⟩ := hS.bddAbove_image (continuous_apply j).abs.continuousOn
  let R := max R0 0
  have r0 : 0 ≤ R := le_max_right _ _
  have rS (y : Coord q) (hy : y∈S) : |y j| ≤ R :=
    (br (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have ys (x : Coord d) : ∀ᵐ y ∂κ x, y∈S := ae_iff.mpr (cs x)
  have ps : ∀ᵐ p ∂phaseMeasure Ω κ, p.2∈S :=
    Measure.ae_compProd_of_ae_ae (hS.isClosed.measurableSet.preimage measurable_snd) (Eventually.of_forall ys)
  have bm (x : Coord d) : m x∈Icc 0 (R^2) := by
    have i2 : MemLp (fun y : Coord q ↦ y j) 2 (κ x) :=
      compact_support_coordinate_memLp (κ x) hS (cs x) j
    have im := (memLp_two_iff_integrable_sq i2.aestronglyMeasurable).mp i2
    refine ⟨integral_nonneg fun y ↦ sq_nonneg _,?_⟩
    have D := integral_mono_ae im (integrable_const (R^2)) ((ys x).mono fun y hy ↦ by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) r0).mpr (rS y hy))
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using D
  have im : LocallyIntegrable m volume :=
    (locallyIntegrable_const (R^2)).mono mm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (bm x).1,abs_of_nonneg (sq_nonneg R)] using (bm x).2)
  have vj := admissible_coordinate_memLp hv i j
  have v1 := vj.integrable (by norm_num)
  have v2 := (memLp_two_iff_integrable_sq vj.aestronglyMeasurable).mp vj
  have iL : Integrable (fun p : Phase d q ↦ p.2 j*v i p j) (phaseMeasure Ω κ) :=
    (v1.norm.const_mul R).mono' ((mJ.comp measurable_snd).mul mV).aestronglyMeasurable (ps.mono fun p hp ↦ by
      rw [norm_mul,Real.norm_eq_abs (p.2 j)]
      exact mul_le_mul_of_nonneg_right (rS _ hp) (norm_nonneg _))
  have iA : Integrable A volume := (integrable_indicator_iff hΩ.measurableSet).mpr
    (integral_fiber_integrable (Ω:=Ω) (κ:=κ) iL)
  have iW : Integrable W (volume.restrict Ω) :=
    integral_fiber_integrable (Ω:=Ω) (κ:=κ) v2
  have w0 (x : Coord d) : 0 ≤ W x := integral_nonneg fun y ↦ sq_nonneg _
  have iB : Integrable (fun x ↦ Real.sqrt (B x)) volume := by
    have H : Integrable (fun x ↦ Real.sqrt (W x)) (volume.restrict Ω) := by
      apply ((integrable_const (1:ℝ)).add iW).mono' mW.sqrt.aestronglyMeasurable
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
        change Real.sqrt (W x) ≤ 1+W x
        nlinarith [Real.sq_sqrt (w0 x),sq_nonneg (Real.sqrt (W x)-1),w0 x]
    have id : (fun x ↦ Real.sqrt (B x)) = Ω.indicator (fun x ↦ Real.sqrt (W x)) := by
      funext x
      by_cases hx : x∈Ω <;> simp [B,hx]
    rw [id,integrable_indicator_iff hΩ.measurableSet]
    exact H
  have wAE₀ : ∀ᵐ x ∂volume.restrict Ω, (L x)^2 ≤ m x * W x := by
    have I := ((Measure.integrable_compProd_iff v2.aestronglyMeasurable).mp v2).1
    filter_upwards [I] with x hx
    have my : Measurable (fun y ↦ v i (x,y) j) :=
      mV.comp (measurable_const.prodMk measurable_id)
    exact square_moment_flux_sq_bound (compact_support_coordinate_memLp (κ x) hS (cs x) j)
      ((memLp_two_iff_integrable_sq my.aestronglyMeasurable).mpr hx)
  have wAE' := (ae_restrict_iff' hΩ.measurableSet).mp wAE₀
  have wAE : ∀ᵐ x ∂volume, 0 ≤ B x ∧ (A x)^2 ≤ m x * B x := by
    filter_upwards [wAE'] with x hx
    by_cases t : x∈Ω
    · simpa only [A,B,indicator_of_mem t] using And.intro (w0 x) (hx t)
    · simp only [A,B,indicator_of_notMem t,zero_le,pow_two,zero_mul,mul_zero,le_refl,and_self]
  have h : weakDirectionalDerivative volume Ω (Pi.single i 1) m (fun x ↦ 2*A x) := by
    intro ψ hψ hc hs
    have J := obs ψ hψ hc hs
    have X : (fun x ↦ (∫ y,2*y j*v i (x,y) j ∂κ x)*ψ x) = (fun x ↦ (2*A x)*ψ x) := by
      funext x
      by_cases hx : x∈Ω
      · have K : (∫ y,2*y j*v i (x,y) j ∂κ x) = 2*L x := by simp [L,mul_assoc,integral_const_mul]
        simp [A,hx,K]
      · simp [image_eq_zero_of_notMem_tsupport (fun z ↦ hx (hs z))]
    rw [← X]
    exact J
  obtain ⟨H,bound⟩ := weakCoordinate_sqrt_moment hΩ (Pi.single i 1) (sq_nonneg R) im mm
    (mL.indicator hΩ.measurableSet) iA iB bm wAE h
  have equalTest : ∀ ψ : Coord d → ℝ, tsupport ψ ⊆ Ω →
      (fun x ↦ (A x/U x)*ψ x) = fun x ↦ (L x/U x)*ψ x := by
    intro ψ hs
    funext x
    by_cases hx : x∈Ω
    · simp [A,hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun z ↦ hx (hs z))]
  have K : weakDirectionalDerivative volume Ω (Pi.single i 1) U (fun x ↦ L x/U x) := by
    intro ψ hψ hc hs
    have A0 := H ψ hψ hc hs
    change _ = -(∫ x,(A x/U x)*ψ x) at A0
    rw [equalTest ψ hs] at A0
    exact A0
  have Y : ∀ᵐ x ∂volume.restrict Ω, (L x/U x)^2 ≤ W x := by
    filter_upwards [ae_restrict_of_ae bound,ae_restrict_mem hΩ.measurableSet] with x hx hxx
    simpa only [A,B,indicator_of_mem hxx] using hx
  have mU : Measurable U := mm.sqrt
  have iGrad := iW.mono' ((mL.div mU).pow_const 2).aestronglyMeasurable (Y.mono fun x hx ↦ by
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  exact ⟨K,iGrad,integral_mono_ae iGrad iW Y⟩

#print axioms kinetic_coordinateRMS_weak_and_energy
end
end WassersteinHarmonicMapUniqueness
