import MathProofs.WassersteinChordTraceEnergy
import MathProofs.WassersteinLiftedProbeGeometry
import MathProofs.WassersteinTraceProbeBound

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Function
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 2200000
variable {d q : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => Coord (d+1)
local notation "Y" => Coord q
local notation "P" => Phase (d+1) q
local notation "T" => phaseCoordinatesToEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "V" => Measure.restrict ℒ (sourceBall (d+1))
local notation "M" => Measure.prod ℒ V

def liftedRemainder (Ω U : Set E) (e : E) (t : ℝ) (f : E → ℝ) (p : E×E) : ℝ :=
  (liftedPairs Ω U t).indicator (fun p ↦ 3*(‖e‖^2*traceProbe f (liftTrace1 e t) p+
    traceProbe f (liftTrace2 e t) p+‖e‖^2*traceProbe f (liftTrace3 e t) p)) p

theorem liftedRemainder_nonneg {Ω U : Set E} {e : E} {t : ℝ} {f : E → ℝ}
    (nf : ∀ x, 0 ≤ f x) (p : E×E) :
    0 ≤ liftedRemainder Ω U e t f p := by
  apply indicator_nonneg
  intro p _
  apply mul_nonneg (by norm_num)
  have H (w : ℝ×E → E) : 0 ≤ traceProbe f w p := integral_nonneg fun _ ↦ nf _
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (H _)) (H _))
    (mul_nonneg (sq_nonneg _) (H _))

theorem liftedRemainder_bound {Ω U : Set E} (oΩ : IsOpen Ω) (mU : MeasurableSet U)
    {κ : Kernel X Y} [IsMarkovKernel κ] {v : Fin (d+1) → P → Y}
    (mv : ∀ i, Measurable (v i))
    (iTr : Integrable (chordTrace κ v) ((ℒ).restrict Ω))
    (dom : ∀ᵐ x ∂(ℒ).restrict Ω, ∀ z : E, chordAction κ v x z ≤ ‖z‖^2*chordTrace κ v x)
    {t : ℝ} (ht : 0 < t) (e : E)
    (lifted : ∀ p ∈ liftedPairs Ω U t,
      straightInterior Ω p.1 (t • e) ∧ straightInterior Ω (p.1+t • e) (t • p.2) ∧
      straightInterior Ω (p.1+t • p.2) (t • e))
    {cost : E×E → ℝ}
    (costBound : ∀ᵐ p ∂M, p ∈ liftedPairs Ω U t →
      cost p ≤ 3*(t^2*(chordAverage Ω κ v t p.1 e+
        chordAverage Ω κ v t (p.1+t • e) p.2+
        chordAverage Ω κ v t (p.1+t • p.2) e))) :
    Integrable (liftedRemainder Ω U e t (chordTrace κ v)) M ∧
    (∫ p, liftedRemainder Ω U e t (chordTrace κ v) p ∂M) ≤
      3*(‖e‖^2+1+‖e‖^2)*(V univ).toReal*
        (∫ x in chordCollar Ω ((‖e‖+2)*t), chordTrace κ v x ∂ℒ) ∧
    (∀ᵐ p ∂M, p ∈ liftedPairs Ω U t →
      cost p ≤ t^2*liftedRemainder Ω U e t (chordTrace κ v) p) := by
  letI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact (sourceBall_compact _).measure_lt_top⟩
  let D := liftedPairs Ω U t
  let C := chordCollar Ω ((‖e‖+2)*t)
  let f := chordTrace κ v
  have mD : MeasurableSet D := liftedPairs_measurable oΩ mU _
  have mC : MeasurableSet C := chordCollar_measurable oΩ _
  have cΩ : C ⊆ Ω := inter_subset_left
  have iC : Integrable f ((ℒ).restrict C) := by
    rw [← Measure.restrict_restrict_of_subset cΩ]
    exact iTr.mono_measure Measure.restrict_le_self
  have w₁ : Measurable (liftTrace1 e t) := (measurable_fst.mul_const t).smul measurable_const
  have w₂ : Measurable (liftTrace2 e t) :=
    measurable_const.add ((measurable_fst.mul_const t).smul measurable_snd)
  have w₃ : Measurable (liftTrace3 e t) := (measurable_snd.const_smul t).add w₁
  have nf (x : E) : 0 ≤ f x := integral_nonneg (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  obtain ⟨I₁,B₁,H₁⟩ := chord_average_le_traceProbe oΩ.measurableSet cΩ mC
    (chordAction_measurable κ mv) (chordAction_nonneg κ v) (chordTrace_measurable κ mv) nf dom iC
    (σ:=V) mD w₁ (fun u hu p hp ↦ (liftedThreeProbe_reach ht.le e lifted hu hp).1)
    (g:=fun _ ↦ e) measurable_const (A:=‖e‖^2) (fun _ _ ↦ le_rfl)
  obtain ⟨I₂,B₂,H₂⟩ := chord_average_le_traceProbe oΩ.measurableSet cΩ mC
    (chordAction_measurable κ mv) (chordAction_nonneg κ v) (chordTrace_measurable κ mv) nf dom iC
    (σ:=V) mD w₂ (fun u hu p hp ↦ (liftedThreeProbe_reach ht.le e lifted hu hp).2.1)
    (g:=id) measurable_id (A:=1) (fun p hp ↦ by
      have h : p.2 ∈ sourceBall (d+1) := hp.2.2.1
      have L : ‖p.2‖ ≤ 1 := by simpa only [sourceBall, Metric.mem_closedBall, dist_zero_right] using h
      simpa using pow_le_pow_left₀ (norm_nonneg _) L 2)
  obtain ⟨I₃,B₃,H₃⟩ := chord_average_le_traceProbe oΩ.measurableSet cΩ mC
    (chordAction_measurable κ mv) (chordAction_nonneg κ v) (chordTrace_measurable κ mv) nf dom iC
    (σ:=V) mD w₃ (fun u hu p hp ↦ (liftedThreeProbe_reach ht.le e lifted hu hp).2.2)
    (g:=fun _ ↦ e) measurable_const (A:=‖e‖^2) (fun _ _ ↦ le_rfl)
  refine ⟨(integrable_indicator_iff mD).mpr ((((I₁.const_mul _).add I₂).add (I₃.const_mul _)).const_mul 3),
    ?_,?_⟩
  · unfold liftedRemainder
    have add₁ := integral_add ((I₁.const_mul (‖e‖^2)).add I₂) (I₃.const_mul (‖e‖^2))
    have add₂ := integral_add (I₁.const_mul (‖e‖^2)) I₂
    simp only [Pi.add_apply] at add₁
    rw [integral_indicator mD,integral_const_mul,add₁,add₂,integral_const_mul,integral_const_mul]
    calc
      _ ≤ 3 * (‖e‖^2*((V univ).toReal*(∫ x in C, f x ∂ℒ))+
          (V univ).toReal*(∫ x in C, f x ∂ℒ)+‖e‖^2*((V univ).toReal*(∫ x in C, f x ∂ℒ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left B₁ (sq_nonneg _)) B₂)
          (mul_le_mul_of_nonneg_left B₃ (sq_nonneg _))) (by norm_num)
      _ = _ := by ring
  · apply (ae_restrict_iff' mD).mp
    have HH := ae_mono (Measure.restrict_le_self (μ:=M) (s:=D)) costBound
    filter_upwards [HH,H₁,H₂,H₃,ae_restrict_mem mD] with p H h₁ h₂ h₃ hp
    refine (H hp).trans ?_
    rw [liftedRemainder,indicator_of_mem hp]
    have h₁' : chordAverage Ω κ v t p.1 e ≤ ‖e‖^2*traceProbe f (liftTrace1 e t) p := h₁
    have h₂' : chordAverage Ω κ v t (p.1+t • e) p.2 ≤ traceProbe f (liftTrace2 e t) p := by
      simpa only [chordAverage,liftTrace2,add_assoc,id_eq,one_mul] using h₂
    have h₃' : chordAverage Ω κ v t (p.1+t • p.2) e ≤ ‖e‖^2*traceProbe f (liftTrace3 e t) p := by
      simpa only [chordAverage,liftTrace3,add_assoc] using h₃
    rw [← mul_assoc (t^2) 3, mul_comm (t^2) 3,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁' h₂') h₃') (sq_nonneg _))
      (by norm_num)

#print axioms liftedRemainder_bound
end
end WassersteinHarmonicMapUniqueness
