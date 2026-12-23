import MathProofs.WassersteinWeakScalarChain
import MathProofs.WassersteinSmoothPlateau
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The square-root regularization on the exact bounded moment range.
The cutoff is needed only to invoke the global smooth scalar chain rule. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem smooth_sqrt_on_bounded_range {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
      ∀ x ∈ Icc 0 R, F x = Real.sqrt (x+ε) ∧ deriv F x = 1/(2*Real.sqrt (x+ε)) := by
  let K := Icc (-(ε/2)) (R+1)
  have S : K ⊆ Ioi (-ε) := fun x hx ↦
    (show -ε < -(ε/2) by linarith).trans_le hx.1
  obtain ⟨η,hη,hηc,hηs,_,η1⟩ := compact_exists_smooth_plateau isCompact_Icc isOpen_Ioi S
  let F (x : ℝ) := η x*Real.sqrt (x+ε)
  refine ⟨F,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x∈tsupport η
    · have x0 : x+ε ≠ 0 := (show 0 < x+ε by have W := hηs hx; change -ε < x at W; linarith).ne'
      have A : ContDiffAt ℝ 1 (fun x : ℝ ↦ x+ε) x := (contDiff_id.add contDiff_const).contDiffAt
      have B : ContDiffAt ℝ 1 (fun x : ℝ ↦ Real.sqrt (x+ε)) x := by
        change ContDiffAt ℝ 1 ((fun z : ℝ ↦ Real.sqrt z) ∘ (fun z : ℝ ↦ z+ε)) x
        exact (Real.contDiffAt_sqrt x0).comp x A
      exact (hη.contDiffAt.of_le (by simp)).mul B
    · have N : ∀ᶠ y : ℝ in 𝓝 x, y ∉ tsupport η := (isClosed_tsupport η).isOpen_compl.mem_nhds hx
      have E : F =ᶠ[𝓝 x] fun _ ↦ 0 := N.mono fun y hy ↦ by
        simp only [F,image_eq_zero_of_notMem_tsupport (show y∉tsupport η from hy),zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq E
  · intro x hx
    have xK : x∈Ioo (-(ε/2)) (R+1) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have NN : ∀ᶠ y : ℝ in 𝓝 x, y∈Ioo (-(ε/2)) (R+1) := isOpen_Ioo.mem_nhds xK
    have E : F =ᶠ[𝓝 x] fun y ↦ Real.sqrt (y+ε) := NN.mono fun y hy ↦
      by simp only [F,η1 y ⟨hy.1.le,hy.2.le⟩,one_mul]
    refine ⟨E.eq_of_nhds,?_⟩
    rw [E.deriv_eq]
    have D := (Real.hasDerivAt_sqrt (x:=(x+ε)) (by linarith [hx.1])).comp x
      ((hasDerivAt_id x).add_const ε)
    simpa only [Function.comp_def,id_eq,mul_one] using D.deriv

theorem weakCoordinate_sqrt_regularized {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) (e : E) {m L : E → ℝ} {R ε : ℝ} (hR : 0 ≤ R)
    (hε : 0 < ε) (hm : LocallyIntegrable m μ)
    (iL : Integrable L μ) (bm : ∀ x, m x ∈ Icc 0 R)
    (h : weakDirectionalDerivative μ U e m (fun x ↦ 2*L x)) :
    weakDirectionalDerivative μ U e (fun x ↦ Real.sqrt (m x+ε))
      (fun x ↦ L x/Real.sqrt (m x+ε)) := by
  obtain ⟨F,hF,B⟩ := smooth_sqrt_on_bounded_range hε hR
  have W := weakDirectionalDerivative_chain_Icc hU e hm (iL.const_mul 2) h
    (Eventually.of_forall bm) hF
  have A : (fun x ↦ F (m x)) = fun x ↦ Real.sqrt (m x+ε) :=
    funext fun x ↦ (B (m x) (bm x)).1
  have D : (fun x ↦ deriv F (m x)*(2*L x)) =
      fun x ↦ L x/Real.sqrt (m x+ε) := by
    funext x
    rw [(B (m x) (bm x)).2]
    have S : Real.sqrt (m x+ε) ≠ 0 := (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (bm x).1 hε)).ne'
    field_simp [S] <;> ring
  rw [A,D] at W
  exact W

#print axioms smooth_sqrt_on_bounded_range
#print axioms weakCoordinate_sqrt_regularized
end
end WassersteinHarmonicMapUniqueness
