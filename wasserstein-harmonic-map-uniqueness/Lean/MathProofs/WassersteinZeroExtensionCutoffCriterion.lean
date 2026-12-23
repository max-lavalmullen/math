import MathProofs.WassersteinWeakDerivativeMollification
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A precise zero-extension criterion for a directional weak equation.
The only boundary input is the vanishing cutoff term; no boundary
regularity or closure property of the domain is assumed in this step. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1150000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
local notation "ℒ" => (volume : Measure E)

theorem weakDirectionalDerivative_zero_extend_of_cutoff_error {U : Set E} (mU : MeasurableSet U)
    {f G : E → ℝ} {e : E} (mf : MemLp f 2 ((ℒ).restrict U)) (mG : MemLp G 2 ((ℒ).restrict U))
    (hw : weakDirectionalDerivative ℒ U e f G)
    (χ : ℕ → E → ℝ)
    (cs : ∀ n, ContDiff ℝ ∞ (χ n)) (cp : ∀ n, HasCompactSupport (χ n))
    (cu : ∀ n, tsupport (χ n) ⊆ U)
    (cb : ∀ n x, ‖χ n x‖ ≤ 1)
    (cL : ∀ᵐ x ∂(ℒ).restrict U, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    (ce : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Tendsto (fun n ↦ ∫ x in U, (f x*ψ x) * fderiv ℝ (χ n) x e) atTop (𝓝 0)) :
    weakDirectionalDerivative ℒ univ e (U.indicator f) (U.indicator G) := by
  intro ψ ps pc _
  let dψ (x : E) := fderiv ℝ ψ x e
  let dχ (n : ℕ) (x : E) := fderiv ℝ (χ n) x e
  let A (x : E) := f x*dψ x
  let B (x : E) := G x*ψ x
  let C (n : ℕ) (x : E) := (f x*ψ x)*dχ n x
  have pd : Continuous dψ := (ps.continuous_fderiv (by simp)).clm_apply continuous_const
  have qd : HasCompactSupport dψ := pc.fderiv_apply ℝ e
  have mψ : MemLp ψ 2 ((ℒ).restrict U) :=
    (show MemLp ψ 2 ℒ from ps.continuous.memLp_of_hasCompactSupport pc).mono_measure Measure.restrict_le_self
  have md : MemLp dψ 2 ((ℒ).restrict U) :=
    (show MemLp dψ 2 ℒ from pd.memLp_of_hasCompactSupport qd).mono_measure Measure.restrict_le_self
  have ia : Integrable A ((ℒ).restrict U) := mf.integrable_mul md
  have ib : Integrable B ((ℒ).restrict U) := mG.integrable_mul mψ
  have ic (n : ℕ) : Integrable (C n) ((ℒ).restrict U) := by
    have cd : Continuous (dχ n) := ((cs n).continuous_fderiv (by simp)).clm_apply continuous_const
    have cc : HasCompactSupport (dχ n) := (cp n).fderiv_apply ℝ e
    obtain ⟨M,hM⟩ := cd.bounded_above_of_compact_support cc
    have ic' := (mf.integrable_mul mψ).bdd_mul cd.aestronglyMeasurable ⟨M,hM⟩
    change Integrable (fun x ↦ dχ n x*(f x*ψ x)) ((ℒ).restrict U) at ic'
    simpa only [C,mul_comm (dχ n _)] using ic' 
  have I (n : ℕ) (X : E → ℝ) (iX : Integrable X ((ℒ).restrict U)) :
      Integrable (fun x ↦ χ n x*X x) ((ℒ).restrict U) :=
    iX.bdd_mul (cs n).continuous.aestronglyMeasurable ⟨1,cb n⟩
  have conv (X : E → ℝ) (iX : Integrable X ((ℒ).restrict U)) :
      Tendsto (fun n ↦ ∫ x in U, χ n x*X x) atTop (𝓝 (∫ x in U,X x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖X x‖)
    · exact fun n ↦ (I n X iX).aestronglyMeasurable
    · exact iX.norm
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (cb n x) (norm_nonneg _)).trans_eq (one_mul _)
    · exact cL.mono fun x hx ↦ by simpa only [one_mul] using hx.mul_const (X x)
  have eq (n : ℕ) :
      ((∫ x in U, χ n x*A x)+(∫ x in U, χ n x*B x))+(∫ x in U,C n x) = 0 := by
    let φ := χ n * ψ
    have φs : ContDiff ℝ ∞ φ := (cs n).mul ps
    have φc : HasCompactSupport φ := (cp n).mul_right
    have φu : tsupport φ ⊆ U := by
      refine (closure_minimal (s:=Function.support φ) (t:=tsupport (χ n)) ?_ (isClosed_tsupport _)).trans (cu n)
      intro x hx
      exact subset_closure (left_ne_zero_of_mul hx)
    have diff (x : E) : f x*fderiv ℝ φ x e = χ n x*A x+C n x := by
      have L := (((cs n).differentiable (by simp) x).hasFDerivAt.mul
        ((ps.differentiable (by simp) x).hasFDerivAt)).fderiv
      change f x*fderiv ℝ (χ n * ψ) x e = _
      rw [L]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,A,C,dψ,dχ]
      ring
    have gg (x : E) : G x*φ x = χ n x*B x := by dsimp [φ,B]; ring
    have W := hw φ φs φc φu
    simp_rw [diff,gg] at W
    have dA : ∀ x ∉ U, χ n x*A x+C n x = 0 := by
      intro x hx
      have k : x ∉ tsupport (χ n) := fun h ↦ hx (cu n h)
      have r : χ n x = 0 := image_eq_zero_of_notMem_tsupport k
      have s : dχ n x = 0 := by simp [dχ,fderiv_of_notMem_tsupport ℝ k]
      simp [C,r,s]
    have dB : ∀ x ∉ U, χ n x*B x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (cu n h)),zero_mul]
    have We := setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U) (μ:=ℒ)
      (f:=fun x ↦ χ n x*A x+C n x) dA
    have Wg := setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U) (μ:=ℒ)
      (f:=fun x ↦ χ n x*B x) dB
    rw [← We,← Wg,integral_add (I n A ia) (ic n)] at W
    linarith only [W]
  have L := ((conv A ia).add (conv B ib)).add (ce ψ ps pc)
  have Lz : Tendsto (fun n ↦ ((∫ x in U, χ n x*A x)+(∫ x in U, χ n x*B x))+(∫ x in U,C n x))
      atTop (𝓝 (0:ℝ)) := by simp only [eq,tendsto_const_nhds]
  have z := tendsto_nhds_unique L Lz
  change ((∫ x in U,A x)+(∫ x in U,B x))+0 = 0 at z
  change (∫ x, U.indicator f x*dψ x) = -(∫ x, U.indicator G x*ψ x)
  simp only [← indicator_mul_left,integral_indicator mU]
  change (∫ x in U,A x) = -(∫ x in U,B x)
  linarith only [z]

#print axioms weakDirectionalDerivative_zero_extend_of_cutoff_error
end
end WassersteinHarmonicMapUniqueness
