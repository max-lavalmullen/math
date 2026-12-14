import MathProofs.WassersteinJointSobolevDensity
import Mathlib.Topology.MetricSpace.Thickening

/-! A compact interior-supported weak graph pair is in the actual
zero-Dirichlet closure, by mollifying with a radius smaller than its
positive distance to the exterior. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff Convolution Pointwise
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem dirichlet_graph_mem_of_compact_interior_weak
    {Ω : Set E} (oΩ : IsOpen Ω) {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ)
    (fc : HasCompactSupport f) (supp : tsupport f ⊆ Ω) (h : globalWeakGradient f G) :
    (mf.toLp f,mG.toLp G) ∈ zeroDirichletGraph Ω := by
  obtain ⟨δ,hδ,dΩ⟩ := fc.exists_cthickening_subset_open oΩ supp
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    let r := δ/((n:ℝ)+1)
    have rp : 0 < r := by dsimp [r]; positivity
    ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have tr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ δ/((n:ℝ)+1)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have ra : ∃ K : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ K * (φ n).rIn :=
    ⟨2, Eventually.of_forall fun n ↦ by dsimp [φ]; linarith⟩
  let A (n : ℕ) := mollReal ℒ (φ n) f
  have lc : LocallyIntegrable f ℒ := mf.locallyIntegrable (by norm_num)
  have sa (n : ℕ) : ContDiff ℝ ∞ (A n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ n).contDiff_normed lc
  have ca (n : ℕ) : HasCompactSupport (A n) :=
    HasCompactSupport.convolution (lsmul ℝ ℝ) (φ n).hasCompactSupport_normed fc
  have as (n : ℕ) : tsupport (A n) ⊆ Ω := by
    refine (closure_minimal ?_ Metric.isClosed_cthickening).trans dΩ
    intro x hx
    have hm : x ∈ Function.support ((φ n).normed ℒ) + Function.support f :=
      support_convolution_subset (lsmul ℝ ℝ) hx
    obtain ⟨u,hu,v,hv,rfl⟩ := hm
    rw [(φ n).support_normed_eq] at hu
    have ru : ‖u‖ < (φ n).rOut := by simpa [Metric.mem_ball,dist_zero_right] using hu
    have rd : (φ n).rOut ≤ δ := by
      change δ/((n:ℝ)+1) ≤ δ
      exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact Metric.mem_cthickening_of_dist_le (u+v) v δ (tsupport f)
      (subset_tsupport _ hv) (by simpa [dist_eq_norm] using ru.le.trans rd)
  let a (n : ℕ) := (smooth_test_l2 (sa n) (ca n)).toLp (A n)
  let b (n : ℕ) := (smooth_gradient_l2 (sa n) (ca n)).toLp (gradient (A n))
  have fL : Tendsto a atTop (𝓝 (mf.toLp f)) := mollReal_L2 tr ra mf
  have gL : Tendsto b atTop (𝓝 (mG.toLp G)) := by
    apply L2_euclidean_tendsto_of_coordinates
    intro i
    let v (x : E) := G x i
    have mv : MemLp v 2 ℒ := (sobCoord i).comp_memLp' mG
    have e (n : ℕ) (x : E) : gradient (A n) x i = mollReal ℒ (φ n) v x := by
      rw [gradient_coordinate]
      have H := weakDirectionalDerivative_mollify ((EuclideanSpace.basisFun (Fin d) ℝ) i) lc
        (h ((EuclideanSpace.basisFun (Fin d) ℝ) i)) (φ n) x (subset_univ _)
      have Q : directionGrad G ((EuclideanSpace.basisFun (Fin d) ℝ) i) = v := by
        funext y
        exact EuclideanSpace.inner_basisFun_real (Fin d) (G y) i
      rw [Q] at H
      exact H
    rw [coordinate_toLp]
    apply (mollReal_L2 tr ra mv).congr
    intro n
    rw [show (sobCoord i).compLpL 2 ℒ (b n) =
        ((sobCoord i).comp_memLp' (smooth_gradient_l2 (sa n) (ca n))).toLp
          (fun x ↦ gradient (A n) x i) from coordinate_toLp _ _]
    exact (mollReal_memLp (φ n) mv).toLp_congr _ (Eventually.of_forall fun x ↦ (e n x).symm)
  change (mf.toLp f,mG.toLp G) ∈ closure
    (smoothScalarGradientGraph Ω : Set (U×V))
  exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (a n,b n),
    fun n ↦ ⟨A n,sa n,ca n,as n,rfl⟩,fL.prodMk_nhds gL⟩

#print axioms dirichlet_graph_mem_of_compact_interior_weak
end
end WassersteinHarmonicMapUniqueness
