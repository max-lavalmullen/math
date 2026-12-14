import MathProofs.WassersteinEpigraphExtension
import MathProofs.WassersteinInwardMollifierDensity

/-! Uniform inward translations of a Lipschitz epigraph contain an
entire mollifier ball at every original point. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)

theorem euclideanEpigraph_inward_ball (i : Fin (d+1)) {g : X → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) :
    let A := euclideanVerticalChart i
    let Ω := A.symm ⁻¹' graphEpigraph g
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), ∀ x ∈ Ω,
      Metric.closedBall (x+(C*r) • (EuclideanSpace.single i 1 : E)) r ⊆ Ω := by
  dsimp only
  let L := (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv
  let D := ‖L.symm.toContinuousLinearMap‖
  have D₀ : 0 ≤ D := norm_nonneg _
  let C := ((K:ℝ)+1)*D+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro r r₀ x hx y hy
  let X₀ := L.symm x
  let Y₀ := L.symm y
  let e : E := EuclideanSpace.single i 1
  have Xi : g X₀.1 < X₀.2 := hx
  have LE : L (0,(C*r)) = (C*r) • e := by
    change vertical_coord i (0,C*r) = _
    rw [vertical_coord_line]
    have z : vertical_coord i ((0:X),0) = 0 := L.map_zero
    rw [z,zero_add]
  have center : L.symm (x+(C*r) • e) = (X₀.1,X₀.2+C*r) := by
    rw [map_add,← LE,L.symm_apply_apply]
    apply Prod.ext
    · change X₀.1+0 = X₀.1
      exact add_zero _
    · rfl
  have H := L.symm.toContinuousLinearMap.lipschitz.dist_le_mul y (x+(C*r) • e)
  have J : dist Y₀ (X₀.1,X₀.2+C*r) ≤ D*r := by
    have H₀ : dist (L.symm y) (L.symm (x+(C*r) • e)) ≤ D * dist y (x+(C*r) • e) := H
    rw [center] at H₀
    exact H₀.trans (mul_le_mul_of_nonneg_left hy D₀)
  have Jx : dist Y₀.1 X₀.1 ≤ D*r :=
    (le_max_left (dist Y₀.1 X₀.1) (dist Y₀.2 (X₀.2+C*r))).trans J
  have Jy : dist Y₀.2 (X₀.2+C*r) ≤ D*r :=
    (le_max_right (dist Y₀.1 X₀.1) (dist Y₀.2 (X₀.2+C*r))).trans J
  have Q := (hg.dist_le_mul Y₀.1 X₀.1).trans (mul_le_mul_of_nonneg_left Jx K.2)
  rw [Real.dist_eq,abs_le] at Q Jy
  change g Y₀.1 < Y₀.2
  have t : C*r = (K:ℝ)*(D*r)+D*r+r := by dsimp [C]; ring
  linarith only [Xi,Q.2,Jy.1,t,r₀]

theorem euclidean_epigraph_extension_of_compact_weak (i : Fin (d+1))
    {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ) (fc : HasCompactSupport f)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ
      ((euclideanVerticalChart i).symm ⁻¹' graphEpigraph g) z f (directionGrad G z)) :
    let m := (euclidean_epigraph_open i hg.continuous).measurableSet
    ∃ w : zeroDirichletGraph (Set.univ : Set E),
      vectorLpCut m w.val.1 = vectorLpCut m (mf.toLp f) ∧
      vectorLpCut m w.val.2 = vectorLpCut m (mg.toLp G) := by
  obtain ⟨C,C₀,H⟩ := euclideanEpigraph_inward_ball i hg
  let r (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have r₀ (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have rl : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  let φ (n : ℕ) : ContDiffBump (0:E) := ⟨r n/2,r n,half_pos (r₀ n),half_lt_self (r₀ n)⟩
  let t (n : ℕ) := C*r n
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul rl
  have ra : ∃ B : ℝ, ∀ᶠ n in atTop, (φ n).rOut ≤ B*(φ n).rIn :=
    ⟨2,Eventually.of_forall fun n ↦ by dsimp [φ]; linarith⟩
  have m := (euclidean_epigraph_open i hg.continuous).measurableSet
  obtain ⟨a,sm,cp,cl,cg⟩ := inward_mollifier_joint_density m mf mg fc weak (z := EuclideanSpace.single i 1)
    ht φ rl ra (fun n x hx ↦ H (r n) (r₀ n) x hx)
  exact euclidean_epigraph_extension_of_graph_limit i hg sm cp cl cg

#print axioms euclideanEpigraph_inward_ball
#print axioms euclidean_epigraph_extension_of_compact_weak
end
end WassersteinHarmonicMapUniqueness
