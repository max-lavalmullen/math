import MathProofs.WassersteinRigidCollarGeometry

/-! Quantitative exterior balls for the actual rigid Lipschitz boundary charts.
These balls need not be tangent, even at a single point. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

def ExteriorCorkscrewAt (Ω : Set E) (θ r₀ : ℝ) (y : E) : Prop :=
  ∀ r ∈ Ioo 0 r₀, ∃ z : E, dist z y ≤ r/8 ∧
    closedBall z (θ*r) ⊆ (closure Ω)ᶜ ∩ ball y (r/4)

theorem exteriorCorkscrewAt_antitone {Ω : Set E} {θ θ' r₀ r₀' : ℝ} {y : E}
    (h : ExteriorCorkscrewAt Ω θ r₀ y) (a : θ' ≤ θ) (b : r₀' ≤ r₀) :
    ExteriorCorkscrewAt Ω θ' r₀' y := by
  intro r hr
  obtain ⟨z, hz, hs⟩ := h r ⟨hr.1,hr.2.trans_le b⟩
  refine ⟨z,hz,?_⟩
  intro x hx
  exact hs (show dist x z ≤ θ*r from
    (show dist x z ≤ θ'*r from hx).trans (mul_le_mul_of_nonneg_right a hr.1.le))

set_option maxHeartbeats 1000000 in
theorem local_rigid_exterior_corkscrew {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y₀ : E} (hy₀ : y₀ ∈ frontier Ω) :
    ∃ V : Set E, IsOpen V ∧ y₀ ∈ V ∧ ∃ θ > 0, ∃ r₀ > 0,
      ∀ y ∈ frontier Ω ∩ V, ExteriorCorkscrewAt Ω θ r₀ y := by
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
  let z := A (v.1,g v.1 - h*r)
  have zinv : A.symm z = (v.1,g v.1 - h*r) := A.symm_apply_apply _
  have zp : dist z y ≤ (L:ℝ)*(h*r) := by
    have distp : dist ((v.1,g v.1-h*r) : X × ℝ) v = h*r := by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,vg,
        show g v.1 - h*r - g v.1 = -(h*r) by ring,abs_neg,
        abs_of_pos (mul_pos h0 hr.1),max_eq_right (mul_pos h0 hr.1).le]
    have q := lA.dist_le_mul (v.1,g v.1-h*r) v
    change dist z (A v) ≤ (L:ℝ)*dist ((v.1,g v.1-h*r) : X × ℝ) v at q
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
  have neg : (A.symm x).2 - g (A.symm x).1 < 0 := by
    have lip := graph_height_dist_le lAi lg x z
    change |((A.symm x).2-g (A.symm x).1)-((A.symm z).2-g (A.symm z).1)| ≤
      D*dist x z at lip
    rw [zinv] at lip
    have b := (mul_le_mul_of_nonneg_left xz D0).trans
      (show D*(θ*r) ≤ (h*r)/2 by
        calc
          _ = (D*θ)*r := by ring
          _ ≤ (h/2)*r := mul_le_mul_of_nonneg_right Dθ hr.1.le
          _ = _ := by ring)
    have q := (le_abs_self _).trans (lip.trans b)
    simp only at q
    linarith [mul_pos h0 hr.1]
  let V' := W ∩ {a : E | (A.symm a).2 < g (A.symm a).1}
  have oV' : IsOpen V' := oW.inter
    (isOpen_lt (continuous_snd.comp lAi.continuous) (lg.continuous.comp (continuous_fst.comp lAi.continuous)))
  refine ⟨?_,xy⟩
  intro xcl
  obtain ⟨a,ha,aΩ⟩ := mem_closure_iff_nhds.mp xcl V'
    (oV'.mem_nhds ⟨xW,sub_neg.mp neg⟩)
  have e : a ∈ sobRigidEpigraph i R c g ∩ W := eq ▸ ⟨aΩ,ha.1⟩
  have ag : g (A.symm a).1 < (A.symm a).2 := e.1
  exact (not_lt_of_ge ag.le) ha.2

private theorem positive_below_finite {α : Type*} (S : Finset α)
    (f : α → ℝ) (p : ∀ a ∈ S, 0 < f a) : ∃ t > 0, ∀ a ∈ S, t ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨t,ht,h⟩ := ih (fun j hj ↦ p j (Finset.mem_insert_of_mem hj))
    refine ⟨min t (f a),lt_min ht (p a (Finset.mem_insert_self a S)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right .. 
    · exact (min_le_left ..).trans (h i hi)

theorem bounded_rigid_uniform_exterior_corkscrew {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ θ > 0, ∃ r₀ > 0, ∀ y ∈ frontier Ω, ExteriorCorkscrewAt Ω θ r₀ y := by
  classical
  have comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose V oV memV θ hθ r₀ hr₀ hs using
    fun y : frontier Ω ↦ local_rigid_exterior_corkscrew oΩ charts y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨S,hS⟩ := comp.elim_finite_subcover V oV sub
  obtain ⟨a,ha,ale⟩ := positive_below_finite S θ (fun j _ ↦ hθ j)
  obtain ⟨b,hb,ble⟩ := positive_below_finite S r₀ (fun j _ ↦ hr₀ j)
  refine ⟨a,ha,b,hb,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hy)
  obtain ⟨jS,jV⟩ := mem_iUnion.mp hj
  exact exteriorCorkscrewAt_antitone (hs j y ⟨hy,jV⟩) (ale j jS) (ble j jS)

#print axioms exteriorCorkscrewAt_antitone
#print axioms local_rigid_exterior_corkscrew
#print axioms bounded_rigid_uniform_exterior_corkscrew
end
end WassersteinHarmonicMapUniqueness
