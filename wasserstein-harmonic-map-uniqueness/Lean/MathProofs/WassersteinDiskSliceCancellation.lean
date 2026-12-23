import MathProofs.WassersteinScalarNormalization
import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A continuous zero-boundary function on the disk has zero integral
of each absolutely integrable interior directional derivative. Slice by
actual open chords; endpoints are singletons, not discarded boundary terms. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology ENNReal ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 800000
local notation "E" => SourceEuclidean 2
local notation "C" => Coord 2
local notation "Ω" => (Metric.ball (0:E) 1)
private def diskChordSourceEquiv : Coord 2 ≃L[ℝ] SourceEuclidean 2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
local notation "T" => diskChordSourceEquiv
local notation "D" => (T ⁻¹' Ω)
local notation "K" => (T ⁻¹' Metric.closedBall (0:E) 1)
local notation "μ" => (Measure.restrict (volume : Measure C) D)
local notation "Λ" => (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))

def diskChord (i : Fin 2) (b t : ℝ) : C :=
  (b • (Pi.single (1-i) 1 : C)) + t • (Pi.single i 1 : C)

theorem diskChord_norm_sq (i : Fin 2) (b t : ℝ) :
    ‖T (diskChord i b t)‖^2 = t^2+b^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  fin_cases i <;> simp [diskChord,diskChordSourceEquiv,Pi.single_apply] <;> ring

theorem diskChord_preserving (i : Fin 2) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ diskChord i z.2 z.1) Λ (volume : Measure C) := by
  let A := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have mp : MeasurePreserving A.symm Λ (volume : Measure C) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm A
  fin_cases i
  · convert mp using 1
    funext z
    ext j
    fin_cases j <;> simp [A,diskChord,Pi.single_apply,MeasurableEquiv.piFinTwo_symm_apply]
  · convert mp.comp (measurePreserving_swap : MeasurePreserving Prod.swap Λ Λ) using 1
    funext z
    ext j
    fin_cases j <;> simp [A,diskChord,Pi.single_apply,Function.comp_def,MeasurableEquiv.piFinTwo_symm_apply] <;> rfl

theorem diskChord_embedding (i : Fin 2) :
    MeasurableEmbedding (fun z : ℝ × ℝ ↦ diskChord i z.2 z.1) := by
  let A := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  fin_cases i
  · convert A.symm.measurableEmbedding using 1
    funext z
    ext j
    fin_cases j <;> simp [A,diskChord,Pi.single_apply,MeasurableEquiv.piFinTwo_symm_apply]
  · convert A.symm.measurableEmbedding.comp MeasurableEquiv.prodComm.measurableEmbedding using 1
    funext z
    ext j
    fin_cases j <;> simp [A,diskChord,Pi.single_apply,Function.comp_def,MeasurableEquiv.piFinTwo_symm_apply] <;> rfl

theorem disk_integral_directional_eq_zero {f g : C → ℝ} (i : Fin 2)
    (fc : ContinuousOn f K)
    (fz : ∀ x : C, ‖T x‖ = 1 → f x = 0)
    (fd : ∀ x ∈ D, ∃ A : C →L[ℝ] ℝ, HasFDerivAt f A x ∧ A (Pi.single i 1) = g x)
    (gi : Integrable g μ) :
    (∫ x in D,g x) = 0 := by
  let F := (D).indicator g
  have hD : MeasurableSet D := (Metric.isOpen_ball.preimage (T).continuous).measurableSet
  have fi : Integrable F (volume : Measure C) := (integrable_indicator_iff hD).mpr gi
  let A (z : ℝ × ℝ) := diskChord i z.2 z.1
  have mp : MeasurePreserving A Λ (volume : Measure C) := diskChord_preserving i
  have em : MeasurableEmbedding A := diskChord_embedding i
  have piF : Integrable (F ∘ A) Λ := (mp.integrable_comp_emb em).mpr fi
  rw [← integral_indicator hD]
  change (∫ x,F x) = 0
  rw [← mp.integral_comp em F]
  change (∫ z,(F ∘ A) z ∂Λ) = 0
  rw [integral_prod_symm _ piF]
  apply integral_eq_zero_of_ae
  filter_upwards [piF.prod_left_ae] with b bb
  change (∫ t : ℝ, F (diskChord i b t)) = 0
  change Integrable (fun t : ℝ ↦ F (diskChord i b t)) volume at bb
  by_cases hb : b^2 < 1
  · let r := Real.sqrt (1-b^2)
    have r0 : 0 < r := Real.sqrt_pos.2 (sub_pos.2 hb)
    have rs : r^2 = 1-b^2 := Real.sq_sqrt (sub_nonneg.mpr hb.le)
    have op (t : ℝ) : diskChord i b t ∈ D ↔ t ∈ Ioo (-r) r := by
      change T (diskChord i b t) ∈ Ω ↔ _
      rw [Metric.mem_ball,dist_zero_right]
      have N := diskChord_norm_sq i b t
      constructor
      · intro h
        have V := (sq_lt_sq₀ (norm_nonneg (T (diskChord i b t))) (show (0:ℝ) ≤ 1 by norm_num)).mpr h
        rw [N] at V
        exact abs_lt.mp ((sq_lt_sq₀ (abs_nonneg t) r0.le).mp (by rw [sq_abs,rs]; linarith))
      · intro h
        have B := (sq_lt_sq₀ (abs_nonneg t) r0.le).mpr (abs_lt.mpr h)
        rw [sq_abs,rs] at B
        apply (sq_lt_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).mp
        rw [N]
        linarith
    have cl (t : ℝ) (ht : t ∈ Icc (-r) r) : diskChord i b t ∈ K := by
      change T (diskChord i b t) ∈ Metric.closedBall (0:E) 1
      rw [Metric.mem_closedBall,dist_zero_right]
      have B := (sq_le_sq₀ (abs_nonneg t) r0.le).mpr (abs_le.mpr ht)
      rw [sq_abs,rs] at B
      apply (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).mp
      rw [diskChord_norm_sq]
      linarith
    have ends {t : ℝ} (ht : t = r ∨ t = -r) : ‖T (diskChord i b t)‖ = 1 := by
      have z := norm_nonneg (T (diskChord i b t))
      have h := diskChord_norm_sq i b t
      rcases ht with h' | h' <;> rw [h'] at h z ⊢ <;> nlinarith
    have EQ : (fun t ↦ F (diskChord i b t)) =
        (Ioo (-r) r).indicator (fun t ↦ g (diskChord i b t)) := by
      funext t
      by_cases ht : t ∈ Ioo (-r) r
      · simp [F,ht,(op t).mpr ht]
      · simp [F,ht,not_congr (op t) |>.mpr ht]
    rw [EQ,integral_indicator measurableSet_Ioo]
    rw [EQ,integrable_indicator_iff measurableSet_Ioo] at bb
    have hab : -r ≤ r := by linarith only [r0]
    have II : IntervalIntegrable (fun t ↦ g (diskChord i b t)) volume (-r) r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,integrableOn_Ioc_iff_integrableOn_Ioo]
      exact bb
    have fc' : ContinuousOn (fun t ↦ f (diskChord i b t)) (Icc (-r) r) :=
      fc.comp (by unfold diskChord; fun_prop) cl
    have fd' (t : ℝ) (ht : t ∈ Ioo (-r) r) :
        HasDerivAt (fun s ↦ f (diskChord i b s)) (g (diskChord i b t)) t := by
      obtain ⟨B,hB,eq⟩ := fd _ ((op t).mpr ht)
      have cd : HasDerivAt (diskChord i b) (Pi.single i 1) t := by
        simpa only [diskChord,one_smul] using
          (((hasDerivAt_id t).smul_const (Pi.single i 1 : C)).const_add (b • (Pi.single (1-i) 1 : C)))
      simpa only [Function.comp_def,eq] using hB.comp_hasDerivAt t cd
    have Q := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab fc' fd' II
    rw [intervalIntegral.integral_of_le hab,← setIntegral_congr_set Ioo_ae_eq_Ioc,
      fz _ (ends (Or.inl rfl)), fz _ (ends (Or.inr rfl)),sub_zero] at Q
    exact Q
  · have out (t : ℝ) : diskChord i b t ∉ D := by
      intro h
      change T (diskChord i b t) ∈ Ω at h
      rw [Metric.mem_ball,dist_zero_right] at h
      have B := (sq_lt_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).mpr h
      rw [diskChord_norm_sq] at B
      nlinarith [sq_nonneg t,not_lt.mp hb]
    simp [F,out]

#print axioms diskChord_preserving
#print axioms disk_integral_directional_eq_zero
end
end WassersteinHarmonicMapUniqueness
