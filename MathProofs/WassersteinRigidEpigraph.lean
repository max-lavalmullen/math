import MathProofs.WassersteinEpigraphInwardCone

/-! The verified epigraph theorem in rotated and translated physical
coordinates. No transformation of the data or weak-test hypothesis is assumed. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology NNReal ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)
local notation "ℒ" => (volume : Measure E)

def sobRigidHomeomorph (R : E ≃ₗᵢ[ℝ] E) (c : E) : E ≃ₜ E :=
  R.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)

def sobRigidChart (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) : (X×ℝ) ≃ᵐ E :=
  (euclideanVerticalChart i).trans (sobRigidHomeomorph R c).toMeasurableEquiv

theorem sobRigidChart_preserving (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) :
    MeasurePreserving (sobRigidChart i R c) ((volume : Measure X).prod volume) ℒ :=
  ((measurePreserving_add_right ℒ c).comp R.measurePreserving).comp (euclideanVerticalChart_preserving i)

theorem sobRigidHomeomorph_isometry (R : E ≃ₗᵢ[ℝ] E) (c : E) :
    Isometry (sobRigidHomeomorph R c) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (R x+c) (R y+c) = dist x y
  rw [dist_add_right,R.isometry.dist_eq]

theorem sobRigidChart_lip (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) :
    ∃ K₁ K₂ : ℝ≥0, LipschitzWith K₁ (sobRigidChart i R c) ∧
      LipschitzWith K₂ (sobRigidChart i R c).symm := by
  let L := (euclideanVerticalLinearEquiv i).toContinuousLinearEquiv
  let T := sobRigidHomeomorph R c
  have hT := sobRigidHomeomorph_isometry R c
  have hi : Isometry T.symm := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← hT.dist_eq (T.symm x) (T.symm y),T.apply_symm_apply,T.apply_symm_apply]
  exact ⟨_,_,hT.lipschitz.comp L.toContinuousLinearMap.lipschitz,
    L.symm.toContinuousLinearMap.lipschitz.comp hi.lipschitz⟩

def sobRigidEpigraph (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E) (g : X → ℝ) : Set E :=
  (sobRigidChart i R c).symm ⁻¹' graphEpigraph g

theorem sobRigidEpigraph_open (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    {g : X → ℝ} (hg : Continuous g) : IsOpen (sobRigidEpigraph i R c g) := by
  obtain ⟨_,_,_,h⟩ := sobRigidChart_lip i R c
  exact (isOpen_lt (hg.comp continuous_fst) continuous_snd).preimage h.continuous

theorem sobRigidEpigraph_inward_ball (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), ∀ x ∈ sobRigidEpigraph i R c g,
      Metric.closedBall (x+(C*r) • R (EuclideanSpace.single i 1)) r ⊆ sobRigidEpigraph i R c g := by
  obtain ⟨C,hC,H⟩ := euclideanEpigraph_inward_ball i hg
  refine ⟨C,hC,?_⟩
  let T := sobRigidHomeomorph R c
  have hT := sobRigidHomeomorph_isometry R c
  have add_eq (z : E) (a : ℝ) :
      T (z+a • (EuclideanSpace.single i 1 : E)) =
        T z+a • R (EuclideanSpace.single i 1) := by
    change R (z+a • (EuclideanSpace.single i 1 : E))+c = R z+c+a • R (EuclideanSpace.single i 1)
    rw [map_add,map_smul]
    abel
  intro r hr x hx y hy
  have hxi : T.symm x ∈ (euclideanVerticalChart i).symm ⁻¹' graphEpigraph g := hx
  apply H r hr (T.symm x) hxi
  change dist (T.symm y) (T.symm x+(C*r) • (EuclideanSpace.single i 1 : E)) ≤ r
  rw [← hT.dist_eq (T.symm y), T.apply_symm_apply,add_eq,T.apply_symm_apply]
  exact hy

theorem physicalGraphFold_eq_self_on {Y : Type*} [MeasurableSpace Y]
    (A : X × ℝ ≃ᵐ Y) (g : X → ℝ) {x : Y} (hx : x ∈ A.symm ⁻¹' graphEpigraph g) :
    physicalGraphFold A g x = x := by
  have H : g (A.symm x).1 < (A.symm x).2 := hx
  have e : graphFold g (A.symm x) = A.symm x := by
    apply Prod.ext
    · rfl
    · change g (A.symm x).1 + |(A.symm x).2-g (A.symm x).1| = (A.symm x).2
      rw [abs_of_pos (sub_pos.mpr H)]
      ring
  rw [physicalGraphFold,e,A.apply_symm_apply]

theorem sobRigidEpigraph_extension_of_compact_weak (i : Fin (d+1)) (R : E ≃ₗᵢ[ℝ] E) (c : E)
    {g : X → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    {f : E → ℝ} {G : E → E} (mf : MemLp f 2 ℒ) (mg : MemLp G 2 ℒ) (fc : HasCompactSupport f)
    (weak : ∀ z : E, weakDirectionalDerivative ℒ (sobRigidEpigraph i R c g) z f (directionGrad G z)) :
    let m := (sobRigidEpigraph_open i R c hg.continuous).measurableSet
    ∃ w : zeroDirichletGraph (Set.univ : Set E),
      vectorLpCut m w.val.1 = vectorLpCut m (mf.toLp f) ∧
      vectorLpCut m w.val.2 = vectorLpCut m (mg.toLp G) := by
  let A := sobRigidChart i R c
  have o := sobRigidEpigraph_open i R c hg.continuous
  have m := o.measurableSet
  obtain ⟨C,C₀,H⟩ := sobRigidEpigraph_inward_ball i R c hg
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
  obtain ⟨a,sm,cp,cl,cg⟩ := inward_mollifier_joint_density m mf mg fc weak (z := R (EuclideanSpace.single i 1))
    ht φ rl ra (fun n x hx ↦ H (r n) (r₀ n) x hx)
  obtain ⟨_,_,hA,hAi⟩ := sobRigidChart_lip i R c
  exact folded_graph_extension_of_interior_limit (physicalGraphFold_lip hA hAi hg) o
    (physicalGraphFold_map A (sobRigidChart_preserving i R c) hg.continuous.measurable)
    (fun x hx ↦ physicalGraphFold_eq_self_on A g hx) sm cp
    (fun n ↦ physicalGraphFold_compact_support hA hAi hg (cp n)) cl cg

#print axioms sobRigidChart_preserving
#print axioms sobRigidEpigraph_inward_ball
#print axioms sobRigidEpigraph_extension_of_compact_weak
end
end WassersteinHarmonicMapUniqueness
