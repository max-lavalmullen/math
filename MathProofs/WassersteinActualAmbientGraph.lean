import MathProofs.WassersteinWeakGraphCutoff
import MathProofs.WassersteinAmbientGraphTrace
import MathProofs.WassersteinEuclideanWeakPoisson

/-! Realization of the full ambient weak Sobolev graph by smooth
compactly supported approximants, including arbitrary noncompact states. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem gradient_comp_dilation {φ : E → ℝ} (hφ : Differentiable ℝ φ) (a : ℝ) (x : E) :
    gradient (fun y ↦ φ (a • y)) x = a • gradient φ (a • x) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hL (y : E) : L y = a • y := rfl
  apply ext_inner_right ℝ
  intro z
  rw [gradient_inner_eq_fderiv,real_inner_smul_left,gradient_inner_eq_fderiv]
  change fderiv ℝ (φ ∘ L) x z = a*fderiv ℝ φ (a • x) z
  rw [fderiv_comp x (hφ (L x)) L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply,hL,hL,map_smul,smul_eq_mul]

theorem euclidean_smooth_cutoff_exhaustion :
    ∃ (χ : ℕ → E → ℝ) (C : ℝ), (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ n x, ‖gradient (χ n) x‖ ≤ C) ∧
      (∀ x, Tendsto (fun n ↦ χ n x) atTop (𝓝 1)) ∧
      (∀ x, Tendsto (fun n ↦ gradient (χ n) x) atTop (𝓝 0)) := by
  let φ : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  let a (n : ℕ) := (1:ℝ)/((n:ℝ)+1)
  have a0 (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have a1 (n : ℕ) : a n ≤ 1 := by dsimp [a]; rw [div_le_iff₀ (by positivity)]; simp
  have al : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  let χ (n : ℕ) (x : E) := φ (a n • x)
  have hcont := gradient_contDiff_supported φ.contDiff φ.hasCompactSupport
  obtain ⟨C,b⟩ := hcont.1.bounded_above_of_compact_support hcont.2
  have hC : 0 ≤ C := (norm_nonneg (gradient φ (0:E))).trans (b _)
  have sm (n : ℕ) : ContDiff ℝ ∞ (χ n) := φ.contDiff.comp (contDiff_id.const_smul _)
  have cp (n : ℕ) : HasCompactSupport (χ n) := φ.hasCompactSupport.comp_smul (a0 n).ne'
  have diff : Differentiable ℝ (⇑φ) := (show ContDiff ℝ ∞ (⇑φ) from φ.contDiff).differentiable (by simp)
  have g (n : ℕ) (x : E) : ‖gradient (χ n) x‖ ≤ a n*C := by
    rw [gradient_comp_dilation diff, norm_smul,
      Real.norm_of_nonneg (a0 n).le]
    exact mul_le_mul_of_nonneg_left (b _) (a0 n).le
  refine ⟨χ,C,sm,cp,fun n x ↦ ⟨φ.nonneg' _,φ.le_one⟩,
    fun n x ↦ (g n x).trans (by simpa using mul_le_mul_of_nonneg_right (a1 n) hC),?_,?_⟩
  · intro x
    have T : Tendsto (fun n ↦ a n • x) atTop (𝓝 (0:E)) := by
      simpa only [zero_smul] using al.smul (tendsto_const_nhds (x := x))
    simpa only [χ,φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)] using
      (φ.continuous.tendsto 0).comp T
  · intro x
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have L : Tendsto (fun n ↦ a n*C) atTop (𝓝 0) := by
      simpa only [zero_mul] using al.mul (tendsto_const_nhds (x := C))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds L
      (fun _ ↦ norm_nonneg _) (fun n ↦ g n x)

theorem ambient_graph_mem_of_global_weak {f : E → ℝ} {G : E → E}
    (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ) (h : globalWeakGradient f G) :
    (mf.toLp f,mG.toLp G) ∈ zeroDirichletGraph (Set.univ : Set E) := by
  obtain ⟨χ,C,sm,cp,rng,bnd,lim,glim⟩ := euclidean_smooth_cutoff_exhaustion (d := d)
  exact ambient_graph_mem_of_cutoff_exhaustion mf mG h χ sm cp rng bnd lim glim

theorem ambient_graph_actual_weak_iff (f : Lp ℝ 2 ℒ) (G : Lp E 2 ℒ) :
    (f,G) ∈ zeroDirichletGraph (Set.univ : Set E) ↔ globalWeakGradient (⇑f) (⇑G) := by
  constructor
  · intro h z
    exact dirichletGraph_actual_weak_gradient (⟨(f,G),h⟩ : zeroDirichletGraph (Set.univ : Set E)) z
  · intro h
    simpa only [Lp.toLp_coeFn] using ambient_graph_mem_of_global_weak (Lp.memLp f) (Lp.memLp G) h

#print axioms gradient_comp_dilation
#print axioms euclidean_smooth_cutoff_exhaustion
#print axioms ambient_graph_mem_of_global_weak
#print axioms ambient_graph_actual_weak_iff
end
end WassersteinHarmonicMapUniqueness
