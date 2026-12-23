import MathProofs.WassersteinFoldedGraphClosure
import MathProofs.WassersteinJointSobolevDensity

/-! Compact interior weak data are jointly approximated by inward
translations of ambient mollifications, whenever the translated
mollifier ball fits inside the open set. The interior need not
already have a Sobolev extension. -/
open MeasureTheory MeasureTheory.Measure Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

theorem shifted_scalar_L2_tendsto {u : ℕ → U} {v : U}
    (h : Tendsto u atTop (𝓝 v)) {z : E} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ directionalTranslate (μ := ℒ) (t n • z) (u n)) atTop (𝓝 v) := by
  let T : ℝ × U → C(E,E) := fun p ↦ ⟨fun x ↦ x+p.1•z,continuous_id.add continuous_const⟩
  have cT : Continuous T := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (ℝ × U) × E ↦ p.2+p.1.1•z)
    fun_prop
  have P (p : ℝ × U) : MeasurePreserving (T p) ℒ ℒ := measurePreserving_add_right ℒ _
  have C := continuous_snd.compMeasurePreservingLp cT P (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  have L := (C.continuousAt (x := (0,v))).tendsto.comp (ht.prodMk_nhds h)
  have zz : directionalTranslate (μ := ℒ) ((0:ℝ) • z) v = v := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving v (P (0,v))).trans
      (Eventually.of_forall fun x ↦ by simp [T])
  change Tendsto (fun n ↦ directionalTranslate (μ := ℒ) (t n • z) (u n)) atTop
    (𝓝 (directionalTranslate (μ := ℒ) ((0:ℝ) • z) v)) at L
  rwa [zz] at L

theorem sobCoord_cut {S : Set E} (m : MeasurableSet S) (v : V) (i : Fin d) :
    (sobCoord i).compLpL 2 ℒ (vectorLpCut m v) = vectorLpCut m ((sobCoord i).compLpL 2 ℒ v) := by
  let p := sobCoord i
  apply Lp.ext
  filter_upwards [p.coeFn_compLpL (vectorLpCut m v),vectorLpCut_coe m v,
    vectorLpCut_coe m (p.compLpL 2 ℒ v),p.coeFn_compLpL v] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃]
  by_cases hx : x ∈ S
  · simpa only [indicator_of_mem hx] using h₄.symm
  · simp [hx]

theorem inward_mollifier_joint_density {S : Set E} (mS : MeasurableSet S)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ)
    (fc : HasCompactSupport f) (weak : ∀ z : E, weakDirectionalDerivative ℒ S z f (directionGrad G z))
    {z : E} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (φ : ℕ → ContDiffBump (0:E))
    (tr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0))
    (ra : ∃ K : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ K*(φ n).rIn)
    (inside : ∀ n x, x ∈ S → Metric.closedBall (x+t n•z) (φ n).rOut ⊆ S) :
    ∃ (a : ℕ → E → ℝ) (hs : ∀ n, ContDiff ℝ ∞ (a n)) (hc : ∀ n, HasCompactSupport (a n)),
      Tendsto (fun n ↦ vectorLpCut mS ((smooth_test_l2 (hs n) (hc n)).toLp (a n))) atTop
        (𝓝 (vectorLpCut mS (mf.toLp f))) ∧
      Tendsto (fun n ↦ vectorLpCut mS ((smooth_gradient_l2 (hs n) (hc n)).toLp (gradient (a n))))
        atTop (𝓝 (vectorLpCut mS (mg.toLp G))) := by
  let u (n : ℕ) := mollReal ℒ (φ n) f
  let a (n : ℕ) (x : E) := u n (x+t n•z)
  have lc : LocallyIntegrable f ℒ := mf.locallyIntegrable (by norm_num)
  have su (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) (φ n).contDiff_normed lc
  have cu (n : ℕ) : HasCompactSupport (u n) :=
    HasCompactSupport.convolution (lsmul ℝ ℝ) (φ n).hasCompactSupport_normed fc
  have sa (n : ℕ) : ContDiff ℝ ∞ (a n) := (su n).comp (contDiff_id.add contDiff_const)
  have ca (n : ℕ) : HasCompactSupport (a n) := (cu n).comp_homeomorph (Homeomorph.addRight (t n•z))
  have shift_eq {v : E → ℝ} (mv : MemLp v 2 ℒ) (n : ℕ)
      (mh : MemLp (fun x ↦ v (x+t n•z)) 2 ℒ) :
      directionalTranslate (μ := ℒ) (t n•z) (mv.toLp v) = mh.toLp _ :=
    Lp.toLp_compMeasurePreserving mv (measurePreserving_add_right ℒ (t n•z))
  refine ⟨a,sa,ca,?_,?_⟩
  · apply ((vectorLpCut_continuous mS).continuousAt.tendsto).comp
    have L := shifted_scalar_L2_tendsto (mollReal_L2 tr ra mf) (z := z) ht
    exact L.congr fun n ↦ shift_eq (mollReal_memLp (φ n) mf) n (smooth_test_l2 (sa n) (ca n))
  · apply L2_euclidean_tendsto_of_coordinates
    intro i
    let v (x : E) := G x i
    let e := EuclideanSpace.basisFun (Fin d) ℝ i
    have mv : MemLp v 2 ℒ := (sobCoord i).comp_memLp' mg
    have eqv : directionGrad G e = v := funext fun x ↦ EuclideanSpace.inner_basisFun_real (Fin d) (G x) i
    have ea (n : ℕ) (x : E) (hx : x ∈ S) :
        gradient (a n) x i = mollReal ℒ (φ n) v (x+t n•z) := by
      rw [gradient_coordinate]
      have D := (((su n).differentiable (by simp)) (x+t n•z)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t n•z))
      change fderiv ℝ (a n) x e = _
      have D' : HasFDerivAt (a n) (fderiv ℝ (u n) (x+t n•z)) x := by
        simpa only [ContinuousLinearMap.comp_id] using D
      rw [D'.fderiv]
      simpa only [eqv] using weakDirectionalDerivative_mollify e lc (weak e) (φ n)
        (x+t n•z) (inside n x hx)
    let Vn (n : ℕ) := (mollReal_memLp (φ n) mv).comp_measurePreserving
      (measurePreserving_add_right ℒ (t n•z))
    have EL (n : ℕ) : (sobCoord i).compLpL 2 ℒ (vectorLpCut mS
        ((smooth_gradient_l2 (sa n) (ca n)).toLp (gradient (a n)))) =
        vectorLpCut mS ((Vn n).toLp (fun x ↦ mollReal ℒ (φ n) v (x+t n•z))) := by
      rw [sobCoord_cut,coordinate_toLp]
      apply sobLpCut_congr_on mS
      apply (ae_restrict_iff' mS).mpr
      filter_upwards [((sobCoord i).comp_memLp' (smooth_gradient_l2 (sa n) (ca n))).coeFn_toLp,
        (Vn n).coeFn_toLp] with x h₁ h₂ hx
      exact h₁.trans ((ea n x hx).trans h₂.symm)
    rw [sobCoord_cut, coordinate_toLp]
    have A := shifted_scalar_L2_tendsto (mollReal_L2 tr ra mv) (z := z) ht
    have L := (vectorLpCut_continuous mS).continuousAt.tendsto.comp A
    apply L.congr
    intro n
    exact (congrArg (vectorLpCut mS) (shift_eq (mollReal_memLp (φ n) mv) n (Vn n))).trans (EL n).symm

#print axioms shifted_scalar_L2_tendsto
#print axioms inward_mollifier_joint_density
end
end WassersteinHarmonicMapUniqueness
