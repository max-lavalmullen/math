import MathProofs.WassersteinSobolevGraphDensity
import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinL2Multiplier

/-! Compactly supported ambient weak functions have one smooth compact
approximation converging jointly in scalar state and vector gradient. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff Convolution BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

abbrev sobCoord (i : Fin d) : E →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i

theorem gradient_coordinate (f : E → ℝ) (x : E) (i : Fin d) :
    gradient f x i = fderiv ℝ f x ((EuclideanSpace.basisFun (Fin d) ℝ) i) := by
  rw [← gradient_inner_eq_fderiv]
  exact (EuclideanSpace.inner_basisFun_real (Fin d) (gradient f x) i).symm

theorem coordinate_toLp {G : E → E} (m : MemLp G 2 ℒ) (i : Fin d) :
    (sobCoord i).compLpL 2 ℒ (m.toLp G) =
      ((sobCoord i).comp_memLp' m).toLp (fun x ↦ G x i) := by
  apply Lp.ext
  filter_upwards [(sobCoord i).coeFn_compLpL (m.toLp G),m.coeFn_toLp,
    ((sobCoord i).comp_memLp' m).coeFn_toLp] with x a b c
  rw [a,b]
  exact c.symm

theorem L2_euclidean_norm_sq_sum (q : V) :
    ‖q‖^2 = ∑ i : Fin d, ‖(sobCoord i).compLpL 2 ℒ q‖^2 := by
  have H : ‖q‖^2 = ∫ x : E, ‖q x‖^2 := by
    simpa only [Lp.toLp_coeFn] using w_l2_norm_sq (Lp.memLp q)
  have aux (i : Fin d) : ‖(sobCoord i).compLpL 2 ℒ q‖^2 = ∫ x : E, ‖q x i‖^2 := by
    have J := congrArg (fun z : V ↦ ‖(sobCoord i).compLpL 2 ℒ z‖^2) (Lp.toLp_coeFn q (Lp.memLp q))
    change ‖(sobCoord i).compLpL 2 ℒ ((Lp.memLp q).toLp q)‖^2 = _ at J
    rw [coordinate_toLp, w_l2_norm_sq] at J
    exact J.symm
  rw [H]
  simp_rw [aux,EuclideanSpace.norm_sq_eq]
  exact integral_finset_sum _ (fun i _ ↦
    ((sobCoord i).comp_memLp' (Lp.memLp q)).integrable_norm_pow (by decide : (2:ℕ) ≠ 0))

theorem L2_euclidean_tendsto_of_coordinates {I : Type*} {l : Filter I} {q : I → V} {a : V}
    (h : ∀ i : Fin d, Tendsto (fun t ↦ (sobCoord i).compLpL 2 ℒ (q t)) l
      (𝓝 ((sobCoord i).compLpL 2 ℒ a))) :
    Tendsto q l (𝓝 a) := by
  have H (i : Fin d) : Tendsto (fun t ↦ ‖(sobCoord i).compLpL 2 ℒ (q t-a)‖^2) l (𝓝 0) := by
    have A := ((h i).sub (tendsto_const_nhds (x := (sobCoord i).compLpL 2 ℒ a))).norm.pow 2
    simpa only [map_sub,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using A
  have S := tendsto_finset_sum (Finset.univ : Finset (Fin d)) (fun i _ ↦ H i)
  have N : Tendsto (fun t ↦ ‖q t - a‖^2) l (𝓝 0) := by
    simpa only [← L2_euclidean_norm_sq_sum,Finset.sum_const_zero] using S
  have R := (Real.continuous_sqrt.tendsto (0:ℝ)).comp N
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using R

theorem ambient_graph_mem_of_compact_global_weak
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mG : MemLp G 2 ℒ)
    (fc : HasCompactSupport f) (h : globalWeakGradient f G) :
    (mf.toLp f,mG.toLp G) ∈ zeroDirichletGraph (Set.univ : Set E) := by
  let φ (n : ℕ) : ContDiffBump (0 : E) :=
    let r := (1:ℝ)/((n:ℝ)+1)
    have rp : 0 < r := by dsimp [r]; positivity
    ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have tr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)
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
    (smoothScalarGradientGraph (Set.univ : Set E) : Set (U×V))
  exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (a n,b n),
    fun n ↦ ⟨A n,sa n,ca n,subset_univ _,rfl⟩,fL.prodMk_nhds gL⟩

#print axioms L2_euclidean_norm_sq_sum
#print axioms L2_euclidean_tendsto_of_coordinates
#print axioms ambient_graph_mem_of_compact_global_weak
end
end WassersteinHarmonicMapUniqueness
