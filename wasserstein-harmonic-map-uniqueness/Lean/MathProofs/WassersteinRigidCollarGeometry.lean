import MathProofs.WassersteinTwoSidedBoundaryAtlas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Physical distance to the complement selects a nearby boundary point.
In graph coordinates, height above the graph is bounded by this distance
times the Lipschitz constants of the chart and the graph. -/
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 900000

theorem frontier_witness_of_infDist_compl_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (oU : IsOpen U) (nU : Uᶜ.Nonempty) {x : E} (hx : x ∈ U)
    {r : ℝ} (hr : 0 < r) (hd : infDist x Uᶜ < r) :
    ∃ y ∈ frontier U, dist x y < r := by
  obtain ⟨z,zU,zr⟩ := (infDist_lt_iff nU).mp hd
  by_contra! H
  have cov : ball x r ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases h : y ∈ U
    · exact Or.inl h
    · right
      intro h'
      have f : y ∈ frontier U := by rw [oU.frontier_eq]; exact ⟨h',h⟩
      exact (not_lt_of_ge (H y f)) (by simpa only [mem_ball,dist_comm] using hy)
  have D : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
  have P : IsPreconnected (ball x r) := (convex_ball x r).isPreconnected
  rcases P.subset_or_subset oU isClosed_closure.isOpen_compl D cov with l | r'
  · exact zU (l (by simpa only [mem_ball,dist_comm] using zr))
  · exact r' (mem_ball_self hr) (subset_closure hx)

variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => (Fin d → ℝ)

theorem graph_height_dist_le {A : E → X × ℝ} {L K : ℝ≥0}
    (hA : LipschitzWith L A) {g : X → ℝ} (hg : LipschitzWith K g) (x y : E) :
    |((A x).2-g (A x).1)-((A y).2-g (A y).1)| ≤
      ((L:ℝ)*(1+(K:ℝ)))*dist x y := by
  have h1 : dist (A x).1 (A y).1 ≤ dist (A x) (A y) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have h2 : dist (A x).2 (A y).2 ≤ dist (A x) (A y) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have h3 := (hg.dist_le_mul (A x).1 (A y).1).trans
    (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
  have h4 : dist (A x) (A y) ≤ (L:ℝ)*dist x y := hA.dist_le_mul x y
  rw [Real.dist_eq] at h2 h3
  calc
    _ = |((A x).2-(A y).2)-(g (A x).1-g (A y).1)| := by congr 1 <;> ring
    _ ≤ |(A x).2-(A y).2|+|g (A x).1-g (A y).1| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le ((A x).2-(A y).2) (0:ℝ) (g (A x).1-g (A y).1)
    _ ≤ dist (A x) (A y) + (K:ℝ)*dist (A x) (A y) := add_le_add h2 h3
    _ ≤ (L:ℝ)*dist x y + (K:ℝ)*((L:ℝ)*dist x y) :=
      add_le_add h4 (mul_le_mul_of_nonneg_left h4 K.coe_nonneg)
    _ = _ := by ring

/-- Width estimate at a genuine boundary point in a rigid graph chart. -/
theorem rigid_graph_height_le_of_frontier {Ω W : Set E}
    (oΩ : IsOpen Ω) (oW : IsOpen W) (i : Fin (d+1))
    (R : E ≃ₗᵢ[ℝ] E) (c : E) {g : X → ℝ} {K L : ℝ≥0}
    (lg : LipschitzWith K g) (li : LipschitzWith L (sobRigidChart i R c).symm)
    (eq : Ω ∩ W = sobRigidEpigraph i R c g ∩ W)
    {y : E} (hy : y ∈ frontier Ω) (hyW : y ∈ W) (x : E) :
    |((sobRigidChart i R c).symm x).2-g ((sobRigidChart i R c).symm x).1| ≤
      ((L:ℝ)*(1+(K:ℝ)))*dist x y := by
  have z := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hy hyW
  have h := graph_height_dist_le li lg x y
  simpa only [z,sub_self,sub_zero] using h

def inwardPlaqueStrip {Ω : Set E} (p : InwardBoundaryPlaque Ω) (s : ℝ) : Set E :=
  (fun z : X × ℝ ↦ p.A (z.1,z.2+p.g z.1)) '' (p.B ×ˢ Ioc 0 s)

theorem local_rigid_metric_collar_plaque {Ω : Set E} (oΩ : IsOpen Ω)
    (charts : HasRigidLipschitzBoundaryCharts Ω) {y : E} (hy : y ∈ frontier Ω) :
    ∃ (p : InwardBoundaryPlaque Ω) (V : Set E) (ε C : ℝ),
      IsOpen V ∧ y ∈ V ∧ 0 < ε ∧ 0 < C ∧
      (∀ x ∈ p.B, ∀ t ∈ Ioc 0 p.T, p.A (x,p.g x-t) ∉ Ω) ∧
      ∀ ξ ∈ frontier Ω ∩ V, ∀ z ∈ Ω, dist z ξ < ε →
        z ∈ inwardPlaqueStrip p (C*dist z ξ) := by
  have hy' : y ∈ closure Ω \ Ω := by simpa [frontier,oΩ.interior_eq] using hy
  obtain ⟨W,i,R,c,g,K,yW,oW,lg,eq⟩ := charts y hy'.1 hy'.2
  let A := sobRigidChart i R c
  let P (x : X) := A (x,g x)
  obtain ⟨L,Li,lA,lAi⟩ := sobRigidChart_lip i R c
  have lP' : LipschitzWith (L * max 1 K) P := lA.comp
    ((LipschitzWith.id : LipschitzWith 1 (id : X → X)).prodMk lg)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp oW y yW
  let V := Metric.ball y (r/4)
  let B := P ⁻¹' Metric.ball y (r/2)
  let T := r/(4*((L:ℝ)+1))
  have T0 : 0 < T := by dsimp [T]; positivity
  have mB : MeasurableSet B := (Metric.isOpen_ball.measurableSet.preimage lP'.continuous.measurable)
  have nearW (x : X) (hx : x ∈ B) (t : ℝ) (ht : |t| ≤ T) :
      A (x,t+g x) ∈ W := by
    have hD : dist (A (x,t+g x)) (P x) ≤ (L:ℝ)*|t| := by
      have hdist : dist ((x,t+g x) : X × ℝ) (x,g x) = |t| := by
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
  let J := ((L * max 1 K : ℝ≥0) : ℝ) * (Li:ℝ)
  let ε := r/(4*(J+1))
  let C := (Li:ℝ)*(1+(K:ℝ))+1
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  have ε0 : 0 < ε := by dsimp [ε]; positivity
  have C0 : 0 < C := by dsimp [C]; positivity
  have eε : ε * (4*(J+1)) = r := div_mul_cancel₀ _ (by positivity)
  have εr : ε ≤ r/4 := by nlinarith [mul_nonneg ε0.le J0]
  have Jε : J*ε ≤ r/4 := by nlinarith
  refine ⟨p,V,ε,C,Metric.isOpen_ball,Metric.mem_ball_self (by positivity),ε0,C0,?_,?_⟩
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
  · intro ξ hξ z hz hdist
    let u := A.symm z
    let v := A.symm ξ
    have ξd : dist ξ y < r/4 := hξ.2
    have ξW : ξ ∈ W := sub (show dist ξ y < r by linarith)
    have zW : z ∈ W := sub (show dist z y < r by linarith [dist_triangle z ξ y])
    have v0 := rigid_boundary_graph_value oΩ oW i R c lg.continuous eq hξ.1 ξW
    change v.2 = g v.1 at v0
    have eP : P v.1 = ξ := by
      change A (v.1,g v.1) = ξ
      rw [← v0]
      exact A.apply_symm_apply ξ
    have pD : dist (P u.1) ξ ≤ J*dist z ξ := by
      conv_lhs => rw [← eP]
      have fD : dist u.1 v.1 ≤ dist u v := by rw [Prod.dist_eq]; exact le_max_left _ _
      have aD : dist u v ≤ (Li:ℝ)*dist z ξ := lAi.dist_le_mul z ξ
      have pp := (lP'.dist_le_mul u.1 v.1).trans
        (mul_le_mul_of_nonneg_left (fD.trans aD) (NNReal.coe_nonneg _))
      simpa only [J,mul_assoc] using pp
    have Bz : u.1 ∈ B := by
      change dist (P u.1) y < r/2
      have zR := (mul_le_mul_of_nonneg_left hdist.le J0).trans Jε
      linarith [dist_triangle (P u.1) ξ y]
    have zin : z ∈ sobRigidEpigraph i R c g ∩ W := eq ▸ ⟨hz,zW⟩
    have zd : g u.1 < u.2 := zin.1
    let t := u.2-g u.1
    have tp : 0 < t := sub_pos.mpr zd
    have H := rigid_graph_height_le_of_frontier oΩ oW i R c lg lAi eq hξ.1 ξW z
    change |t| ≤ ((Li:ℝ)*(1+(K:ℝ)))*dist z ξ at H
    have tC : t ≤ C*dist z ξ := by
      rw [abs_of_pos tp] at H
      apply H.trans
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) dist_nonneg
    refine ⟨(u.1,t),⟨Bz,⟨tp,tC⟩⟩,?_⟩
    change A (u.1,t+g u.1) = z
    rw [show t+g u.1 = u.2 by simp [t]]
    exact A.apply_symm_apply z

theorem finite_rigid_metric_collar_cover {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (nΩ : Ωᶜ.Nonempty)
    (charts : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (p : frontier Ω → InwardBoundaryPlaque Ω) (S : Finset (frontier Ω))
      (ε C : frontier Ω → ℝ),
      (∀ j, 0 < ε j ∧ 0 < C j) ∧
      (∀ j, ∀ x ∈ (p j).B, ∀ t ∈ Ioc 0 (p j).T, (p j).A (x,(p j).g x-t) ∉ Ω) ∧
      ∀ r > 0, (∀ j ∈ S, r ≤ ε j) →
        Ω ∩ {x | infDist x Ωᶜ < r} ⊆
          ⋃ j ∈ (S : Set (frontier Ω)), inwardPlaqueStrip (p j) (C j * r) := by
  classical
  have comp : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier (bΩ.closure.subset frontier_subset_closure)
  choose p V ε C oV memV epos cpos ext cover using
    fun y : frontier Ω ↦ local_rigid_metric_collar_plaque oΩ charts y.property
  have sub : frontier Ω ⊆ ⋃ y : frontier Ω, V y :=
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,memV ⟨z,hz⟩⟩
  obtain ⟨S,hS⟩ := comp.elim_finite_subcover V oV sub
  refine ⟨p,S,ε,C,fun j ↦ ⟨epos j,cpos j⟩,ext,?_⟩
  intro r r0 rε z hz
  obtain ⟨ξ,hξ,dξ⟩ := frontier_witness_of_infDist_compl_lt oΩ nΩ hz.1 r0 hz.2
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hS hξ)
  obtain ⟨js,jV⟩ := mem_iUnion.mp hj
  have dr : dist z ξ < r := dξ
  have pr := cover j ξ ⟨hξ,jV⟩ z hz.1 (dr.trans_le (rε j js))
  obtain ⟨⟨x,t⟩,ht,hzt⟩ := pr
  refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨js,⟨(x,t),⟨ht.1,⟨ht.2.1,?_⟩⟩,hzt⟩⟩⟩
  exact ht.2.2.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using dξ.le) (cpos j).le)

#print axioms frontier_witness_of_infDist_compl_lt
#print axioms graph_height_dist_le
#print axioms rigid_graph_height_le_of_frontier
#print axioms local_rigid_metric_collar_plaque
#print axioms finite_rigid_metric_collar_cover
end
end WassersteinHarmonicMapUniqueness
