import MathProofs.WassersteinRigidInteriorCorridor

/-! The matching interior corkscrew ball from the same rigid graph
chart. As with the exterior construction, no tangent-ball condition
is imposed at a Lipschitz corner. -/
open Set Metric MeasureTheory
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

def InteriorCorkscrewAt (Ω : Set E) (θ r₀ : ℝ) (y : E) : Prop :=
  ∀ r ∈ Ioo 0 r₀, ∃ z : E, dist z y ≤ r/8 ∧ closedBall z (θ*r) ⊆ Ω ∩ ball y (r/4)

theorem interiorCorkscrewAt_antitone {Ω : Set E} {θ θ' r₀ r₀' : ℝ} {y : E}
    (h : InteriorCorkscrewAt Ω θ r₀ y) (a : θ' ≤ θ) (b : r₀' ≤ r₀) :
    InteriorCorkscrewAt Ω θ' r₀' y := by
  intro r hr
  obtain ⟨z,hz,hs⟩ := h r ⟨hr.1,hr.2.trans_le b⟩
  exact ⟨z,hz,(closedBall_subset_closedBall (mul_le_mul_of_nonneg_right a hr.1.le)).trans hs⟩

set_option maxHeartbeats 1000000 in
theorem local_rigid_interior_corkscrew {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y₀ : E} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧ ∃ θ > 0, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω ∩ V, InteriorCorkscrewAt Ω θ r₀ y := by
  have hy' : y₀ ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy₀
  obtain ⟨W,i,R,c,g,K,hyW,oW,lg,eq⟩ := charts y₀ hy'.1 hy'.2
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp oW y₀ hyW
  let A := sobRigidChart i R c
  obtain ⟨L,Li,lA,lAi⟩ := sobRigidChart_lip i R c
  let D := (Li:ℝ)*(1+(K:ℝ))
  let h : ℝ := (8*((L:ℝ)+1))⁻¹
  let θ : ℝ := h / (2*(D+1))
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have h0 : 0 < h := by dsimp [h]; positivity
  have θ0 : 0 < θ := by dsimp [θ]; positivity
  have eH : h*(8*((L:ℝ)+1)) = 1 := inv_mul_cancel₀ (by positivity)
  have eΘ : θ*(2*(D+1)) = h := div_mul_cancel₀ _ (by positivity)
  have hL : (L:ℝ)*h ≤ 1/8 := by
    nlinarith [mul_nonneg (show 0 ≤ (L:ℝ) by positivity) h0.le]
  have h8 : h ≤ 1/8 := by
    nlinarith [mul_nonneg (show 0 ≤ (L:ℝ) by positivity) h0.le]
  have θ16 : θ ≤ 1/16 := by nlinarith [mul_nonneg θ0.le D0]
  have Dθ : D*θ ≤ h/2 := by nlinarith
  refine ⟨ball y₀ (s/2),isOpen_ball,mem_ball_self (by positivity),
    θ,θ0,s/2,by positivity,?_⟩
  intro y hy r hr
  have yr : dist y y₀ < s/2 := hy.2
  have yW : y ∈ W := sub (show dist y y₀ < s by linarith)
  let v := A.symm y
  have vg : v.2 = g v.1 := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hy.1 yW
  let z := A (v.1,g v.1 + h*r)
  have zinv : A.symm z = (v.1,g v.1 + h*r) := A.symm_apply_apply _
  have zp : dist z y ≤ (L:ℝ)*(h*r) := by
    have distp : dist ((v.1,g v.1+h*r) : X × ℝ) v = h*r := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,vg,
        show g v.1 + h*r - g v.1 = h*r by ring,
        abs_of_pos (mul_pos h0 hr.1),max_eq_right (mul_pos h0 hr.1).le]
    have q := lA.dist_le_mul (v.1,g v.1+h*r) v
    change dist z (A v) ≤ (L:ℝ)*dist ((v.1,g v.1+h*r) : X × ℝ) v at q
    have eAy : A v = y := A.apply_symm_apply y
    rwa [distp,eAy] at q
  have zy : dist z y ≤ r/8 := by
    calc
      _ ≤ (L:ℝ)*(h*r) := zp
      _ = ((L:ℝ)*h)*r := by ring
      _ ≤ (1/8)*r := mul_le_mul_of_nonneg_right hL hr.1.le
      _ = _ := by ring
  refine ⟨z,zy,?_⟩
  intro x hx
  have xz : dist x z ≤ θ*r := hx
  have xy : dist x y < r/4 := by
    have b := mul_le_mul_of_nonneg_right θ16 hr.1.le
    linarith [dist_triangle x z y,hr.1]
  have xW : x ∈ W := sub (show dist x y₀ < s by linarith [dist_triangle x y y₀,hr.2])
  have pos : 0 < (A.symm x).2 - g (A.symm x).1 := by
    have lip := graph_height_dist_le lAi lg z x
    change |((A.symm z).2-g (A.symm z).1)-((A.symm x).2-g (A.symm x).1)| ≤
      D*dist z x at lip
    rw [zinv,dist_comm z x] at lip
    have b := (mul_le_mul_of_nonneg_left xz D0).trans
      (show D*(θ*r) ≤ (h*r)/2 by
        calc
          _ = (D*θ)*r := by ring
          _ ≤ (h/2)*r := mul_le_mul_of_nonneg_right Dθ hr.1.le
          _ = _ := by ring)
    have q := (le_abs_self _).trans (lip.trans b)
    simp only at q
    linarith [mul_pos h0 hr.1]
  have xG : x ∈ sobRigidEpigraph i R c g := sub_pos.mp pos
  exact ⟨(show x ∈ Ω ∩ W from eq.symm ▸ ⟨xG,xW⟩).1,xy⟩

theorem bounded_rigid_uniform_interior_corkscrew {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ θ > 0, ∃ r₀ > 0, ∀ y ∈ frontier Ω, InteriorCorkscrewAt Ω θ r₀ y := by
  classical
  have comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose V oV memV θ hθ r₀ hr₀ hs using
    fun y : frontier Ω ↦ local_rigid_interior_corkscrew oΩ charts y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨S,hS⟩ := comp.elim_finite_subcover V oV sub
  obtain ⟨a,ha,ale⟩ := finite_positive_lower_surface S θ (fun j _ ↦ hθ j)
  obtain ⟨b,hb,ble⟩ := finite_positive_lower_surface S r₀ (fun j _ ↦ hr₀ j)
  refine ⟨a,ha,b,hb,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hy)
  obtain ⟨jS,jV⟩ := mem_iUnion.mp hj
  exact interiorCorkscrewAt_antitone (hs j y ⟨hy,jV⟩) (ale j jS) (ble j jS)

theorem interiorCorkscrew_depth {Ω : Set E} (ne : Ωᶜ.Nonempty) {y : E}
    {θ r₀ : ℝ} (θ0 : 0 < θ) (h : InteriorCorkscrewAt Ω θ r₀ y) {r : ℝ}
    (hr : r ∈ Ioo 0 r₀) :
    ∃ z ∈ Ω, dist z y ≤ r/8 ∧ θ*r ≤ infDist z Ωᶜ := by
  obtain ⟨z,hz,hs⟩ := h r hr
  have b0 := (mul_pos θ0 hr.1).le
  refine ⟨z,(hs (mem_closedBall_self b0)).1,hz,(le_infDist ne).2 ?_⟩
  intro u hu
  rw [dist_comm]
  by_contra! lt
  exact hu (hs (show u ∈ closedBall z (θ*r) from lt.le)).1

#print axioms local_rigid_interior_corkscrew
#print axioms bounded_rigid_uniform_interior_corkscrew
#print axioms interiorCorkscrew_depth
end
end WassersteinHarmonicMapUniqueness
