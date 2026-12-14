import MathProofs.WassersteinBilipCollarGeometry

/-! An inward vertical line of a rigid Lipschitz graph chart stays in a
fixed nontangential approach region. The bound is for distance to the
entire complement, not just to the graph inside the chart. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "Z" => (Fin d → ℝ)

def inwardApproachRegion (Ω : Set E) (y : E) (M : ℝ) : Set E :=
  {z ∈ Ω | dist z y ≤ M * infDist z Ωᶜ}

def PlaqueHasUniformApproach {Ω : Set E} (p : InwardBoundaryPlaque Ω) : Prop :=
  ∃ M > 0, ∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T,
    p.A (x,t+p.g x) ∈ inwardApproachRegion Ω (p.A (x,p.g x)) M

set_option maxHeartbeats 1200000 in
theorem local_rigid_bilip_approach_plaque {Ω : Set E} (oΩ : IsOpen Ω)
    (nΩ : Ωᶜ.Nonempty) (charts : HasRigidLipschitzBoundaryCharts Ω) {y : E}
    (hy : y ∈ frontier Ω) :
    ∃ (p : InwardBoundaryPlaque Ω) (V : Set E),
      IsOpen V ∧ y ∈ V ∧ HasLipschitzFaceProjection p ∧
      (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) ∧
      (frontier Ω ∩ V ⊆ p.patch) ∧ PlaqueHasUniformApproach p := by
  have hy' : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
  obtain ⟨W,i,R,c,g,K,yW,oW,lg,eq⟩ := charts y hy'.1 hy'.2
  let A := sobRigidChart i R c
  let P (x : Z) := A (x,g x)
  obtain ⟨L,Li,lA,lAi⟩ := sobRigidChart_lip i R c
  have lP' : LipschitzWith (L * max 1 K) P := lA.comp
    ((LipschitzWith.id : LipschitzWith 1 (id : Z → Z)).prodMk lg)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp oW y yW
  let V := Metric.ball y (r/4)
  let B := P ⁻¹' Metric.ball y (r/2)
  let T := r/(4*((L:ℝ)+1))
  have T0 : 0 < T := by dsimp [T]; positivity
  have mB : MeasurableSet B := (Metric.isOpen_ball.measurableSet.preimage lP'.continuous.measurable)
  have nearW (x : Z) (hx : x ∈ B) (t : ℝ) (ht : |t| ≤ T) :
      A (x,t+g x) ∈ W := by
    have hD : dist (A (x,t+g x)) (P x) ≤ (L:ℝ)*|t| := by
      have hdist : dist ((x,t+g x) : Z × ℝ) (x,g x) = |t| := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_right,
          max_eq_right (abs_nonneg t)]
      simpa only [P,hdist] using lA.dist_le_mul (x,t+g x) (x,g x)
    have hL : (L:ℝ)*|t| ≤ r/4 := by
      have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ (L:ℝ) by positivity)
      have eT : T*(4*((L:ℝ)+1)) = r := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ T from T0.le) (show 0 ≤ (L:ℝ) by positivity)]
    have yD : dist (P x) y < r/2 := hx
    apply sub
    change dist (A (x,t+g x)) y < r
    linarith [dist_triangle (A (x,t+g x)) (P x) y]
  let p : InwardBoundaryPlaque Ω :=
    ⟨A,g,R (euclideanVerticalLinearEquiv i (0,1)),sobRigidChart_vertical_line i R c,
      sobRigidChart_preserving i R c,B,mB,lg.continuous.measurable,_,lP',T,T0, by
        intro x hx t ht
        have hW := nearW x hx t (by simpa only [abs_of_pos ht.1] using ht.2)
        have inG : A (x,t+g x) ∈ sobRigidEpigraph i R c g := by
          change A.symm (A (x,t+g x)) ∈ graphEpigraph g
          rw [A.symm_apply_apply]
          change g x < t+g x
          linarith [ht.1]
        exact (show A (x,t+g x) ∈ Ω ∩ W from eq.symm ▸ ⟨inG,hW⟩).1⟩
  refine ⟨p,V,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),
    ⟨1*Li,LipschitzWith.prod_fst.comp lAi⟩,?_,?_,?_⟩
  · intro x hx t ht inside
    change A (x,g x-t) ∈ Ω at inside
    have hW := nearW x hx (-t) (by simpa only [abs_neg,abs_of_pos ht.1] using ht.2)
    rw [show -t+g x = g x-t by ring] at hW
    have inG := (show A (x,g x-t) ∈ Ω ∩ W from ⟨inside,hW⟩)
    rw [eq] at inG
    have bad := inG.1
    change A.symm (A (x,g x-t)) ∈ graphEpigraph g at bad
    rw [A.symm_apply_apply] at bad
    change g x < g x-t at bad
    linarith [ht.1]
  · intro ξ hξ
    let v := A.symm ξ
    have ξd : dist ξ y < r/4 := hξ.2
    have ξW : ξ ∈ W := sub (show dist ξ y < r by linarith)
    have v0 := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hξ.1 ξW
    change v.2 = g v.1 at v0
    have eP : P v.1 = ξ := by
      change A (v.1,g v.1) = ξ
      rw [← v0]
      exact A.apply_symm_apply ξ
    refine ⟨v.1,?_,eP⟩
    change dist (P v.1) y < r/2
    rw [eP]
    linarith
  · let D := (Li:ℝ)*(1+(K:ℝ))
    let M := max 1 ((L:ℝ)*D)
    have M0 : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨M,M0,?_⟩
    intro x hx t ht
    let z := A (x,t+g x)
    have ht0 := ht.1
    have hzt : dist z (P x) ≤ (L:ℝ)*t := by
      have distp : dist ((x,t+g x) : Z × ℝ) (x,g x) = t := by
        rw [Prod.dist_eq,dist_self,Real.dist_eq,add_sub_cancel_right,abs_of_pos ht.1,
          max_eq_right ht.1.le]
      simpa only [z,P,distp] using lA.dist_le_mul (x,t+g x) (x,g x)
    have hzr : dist z (P x) ≤ r/4 := by
      have h := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ (L:ℝ) by positivity)
      have eT : T*(4*((L:ℝ)+1)) = r := div_mul_cancel₀ _ (by positivity)
      have bound : (L:ℝ)*t ≤ r/4 := by
        nlinarith [mul_nonneg (show 0 ≤ T from T0.le) (show 0 ≤ (L:ℝ) by positivity)]
      exact hzt.trans bound
    refine ⟨p.inside x hx t ht,?_⟩
    change dist z (P x) ≤ M * infDist z Ωᶜ
    have hM : ∀ a ∈ Ωᶜ, dist z (P x) ≤ M*dist z a := by
      intro a ha
      by_cases near : dist z a < r/4
      · have hpx : dist (P x) y < r/2 := hx
        have haW : a ∈ W := sub (show dist a y < r from by
          linarith [dist_triangle a z y,dist_triangle z (P x) y, dist_comm a z])
        have ae : ¬ g (A.symm a).1 < (A.symm a).2 := by
          intro agg
          have memE : a ∈ sobRigidEpigraph i R c g := agg
          exact ha (show a ∈ Ω ∩ W from eq.symm ▸ ⟨memE,haW⟩).1
        have ph := graph_height_dist_le lAi lg z a
        have zinv : A.symm z = (x,t+g x) := A.symm_apply_apply _
        rw [zinv] at ph
        have lower : t ≤ ((A.symm z).2 - g (A.symm z).1) -
              ((A.symm a).2 - g (A.symm a).1) := by
          rw [zinv]
          change t ≤ t+g x-g x-((A.symm a).2-g (A.symm a).1)
          linarith [le_of_not_gt ae]
        have htd : t ≤ D * dist z a := by
          rw [zinv] at lower
          exact lower.trans ((le_abs_self _).trans ph)
        calc
          _ ≤ (L:ℝ)*t := hzt
          _ ≤ (L:ℝ)*(D*dist z a) := mul_le_mul_of_nonneg_left htd L.coe_nonneg
          _ = ((L:ℝ)*D)*dist z a := by ring
          _ ≤ M*dist z a := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      · calc
          _ ≤ r/4 := hzr
          _ ≤ dist z a := le_of_not_gt near
          _ = 1*dist z a := (one_mul _).symm
          _ ≤ M*dist z a := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    have result : dist z (P x)/M ≤ infDist z Ωᶜ := (le_infDist nΩ).2
      (fun a ha ↦ (div_le_iff₀ M0).mpr (by rw [mul_comm];exact hM a ha))
    rw [div_le_iff₀ M0] at result
    simpa only [mul_comm] using result

theorem finite_rigid_bilip_approach_cover {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (nΩ : Ωᶜ.Nonempty)
    (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (S : Finset (frontier Ω)),
      (∀ j ∈ S, HasLipschitzFaceProjection (p j)) ∧
      (∀ j ∈ S, ∀ x ∈ (p j).B, ∀ t ∈ Ioc 0 (p j).T, (p j).A (x,(p j).g x-t) ∉ Ω) ∧
      (frontier Ω ⊆ ⋃ j ∈ (S : Set (frontier Ω)), (p j).patch) ∧
      (∀ j ∈ S, PlaqueHasUniformApproach (p j)) := by
  classical
  have comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose p V oV memV proj ext cover approach using
    fun y : frontier Ω ↦ local_rigid_bilip_approach_plaque oΩ nΩ charts y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y,hy⟩,memV ⟨y,hy⟩⟩
  obtain ⟨S,hS⟩ := comp.elim_finite_subcover V oV sub
  refine ⟨p,S,fun j _ ↦ proj j,fun j _ ↦ ext j,?_,fun j _ ↦ approach j⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hy)
  obtain ⟨jS,jV⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨jS,cover j ⟨hy,jV⟩⟩⟩

#print axioms local_rigid_bilip_approach_plaque
#print axioms finite_rigid_bilip_approach_cover
end
end WassersteinHarmonicMapUniqueness
